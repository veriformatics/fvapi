import FvapiProof.Store.N26Batch
import Fvapi.Store.DevCapture

/-! Store walks SW-N26b w2: a paged observation's start (`DevRuntime.startObservation`, on counts)
against E-A57 §§2–3 over the frozen eager capture. `Fits … c` = at chunk size `c` the held events +
the descriptor fit the observation bytes, and the descriptor's reply, every page a client can ask
for and every section's empty last page fit the frame limit. A start succeeds at the largest such
size in [1, 65,536] and holds the lazy form of the eager transfer at that size (`start_ok`); it
refuses with `observation_limit` only when there is none (`start_refused`). A transfer it started
answers every request for a section it holds with the contract's page, whatever was read before, and
every other request with the typed `invalid` (`page_served`).
Premises: E-A28 (a digest's width) + the machine's runtime identities. -/

namespace FvapiProof.Store.N26Start

open Fvapi.Json Fvapi.Store Fvapi.Store.ObserveEmit Fvapi.Store.ObserveStart
open FvapiProof.Store.N26Lazy (frozenFits contractPage lazyOf SourceOK AllCaptured ChunkOK HeldLazy
  setFrontier)
open FvapiProof.Store.N26Batch (Windowed)
open FvapiProof.Store.N26Rows (rowView)
open FvapiProof.Store.N26Page (printSize_object memberSize listSize_closed strSize_hex)
open FvapiProof.Store.N22Unique (RuntimeInv)

/-! ## The frozen capture a start stands for -/

/-- E-A25b's eager sections at chunk size `c`. -/
def capture (cap : Capture) (c : Nat) : Array DevTransfer.Section :=
  ModelCapture.sections (cap.machine.map (·.map ModelTables.Tables.project)) cap.acks cap.accepted c

/-- Its sections' names + item counts. -/
def inventory (cap : Capture) (c : Nat) : List (String × Nat) :=
  (capture cap c).toList.map fun E => (E.name, E.items.size)

/-- The eager transfer over it. -/
def eager (cap : Capture) (request : Value) (limit c : Nat) : DevTransfer.Transfer where
  id := cap.id
  kind := "observation"
  chunkBytes := c
  sections := capture cap c
  request := request
  start := descriptor cap c (inventory cap c)
  limit := limit

/-- The descriptor describes that transfer (`DevTransfer.transferValue`) and the frozen epoch. -/
theorem descriptor_eager (cap : Capture) (request : Value) (limit c : Nat) :
    (eager cap request limit c).start = Value.object
      ([("transfer", DevTransfer.transferValue (eager cap request limit c)),
        ("epoch", .int ((cap.machine.map (·.epoch)).getD 1)),
        ("after_sequence", .int ((cap.machine.map (·.afterSequence)).getD 0)),
        ("sequence", .int ((cap.machine.map (·.sequence)).getD 0)),
        ("model", .bool cap.machine.isSome)] ++
        (cap.stopId.map fun stop => [("stop_id", Value.int stop)]).getD []) := by
  simp only [eager, descriptor, DevTransfer.transferValue, inventory, entry, List.map_map,
    Function.comp_def]

theorem capture_names (cap : Capture) (c : Nat) :
    (capture cap c).toList.map (·.name) = names := by
  unfold capture
  cases cap.machine with
  | none =>
    rw [Option.map_none, FvapiProof.Store.N26Sections.sections_none]
    rfl
  | some m =>
    rw [Option.map_some, FvapiProof.Store.N26Sections.sections_some]
    rfl

/-- Every section but `data` is the same at every chunk size. -/
theorem capture_plain (cap : Capture) (c c' : Nat) {E : DevTransfer.Section}
    (hE : E ∈ capture cap c) (hd : E.name ≠ "data") : E ∈ capture cap c' := by
  unfold capture at hE ⊢
  generalize cap.machine.map (·.map ModelTables.Tables.project) = m at hE ⊢
  cases m with
  | none =>
    rw [FvapiProof.Store.N26Sections.sections_none] at hE ⊢
    simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hE ⊢
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (rw [h] at hd; exact absurd rfl hd)
      | simp only [h, true_or, or_true]
  | some m =>
    rw [FvapiProof.Store.N26Sections.sections_some] at hE ⊢
    unfold FvapiProof.Store.N26Sections.sectionsR at hE ⊢
    simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hE ⊢
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (rw [h] at hd; exact absurd rfl hd)
      | simp only [h, true_or, or_true]

theorem name_mem (cap : Capture) (c : Nat) {E : DevTransfer.Section} (hE : E ∈ capture cap c) :
    E.name ∈ names := by
  rw [← capture_names cap c]
  exact List.mem_map_of_mem (Array.mem_toList_iff.mpr hE)

theorem name_section (cap : Capture) (c : Nat) {name : String} (h : name ∈ names) :
    ∃ E ∈ capture cap c, E.name = name := by
  rw [← capture_names cap c] at h
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp h
  exact ⟨E, Array.mem_toList_iff.mp hE, rfl⟩

section
variable {cap : Capture} (inv : ∀ mt, cap.machine = some mt → RuntimeInv mt.persistence.core)
include inv

theorem source_ok (c : Nat) : SourceOK (cap.source c) c := by
  intro mt hm
  have hm' : cap.machine = some mt := hm
  refine ⟨inv mt hm', ?_⟩
  simp only [Capture.source, hm']

theorem total_eq (c : Nat) {E : DevTransfer.Section} (hE : E ∈ capture cap c) :
    total (cap.source c) c E.name = E.items.size := by
  unfold capture at hE
  unfold total
  cases hm : cap.machine with
  | none =>
    rw [hm] at hE
    rw [show (cap.source c).machine = none from hm]
    exact FvapiProof.Store.N26Assembly.sectionTotal_none cap.acks cap.accepted c _ E hE
  | some mt =>
    rw [hm] at hE
    obtain ⟨-, hreg⟩ := source_ok inv c mt hm
    rw [show (cap.source c).machine = some mt from hm, hreg]
    exact FvapiProof.Store.N26Assembly.sectionTotal_some mt (inv mt hm) cap.acks cap.accepted c E hE

theorem totals_eq (c : Nat) : totals (cap.source c) c = inventory cap c := by
  unfold totals inventory
  rw [← capture_names cap c, List.map_map]
  refine List.map_congr_left fun E hE => ?_
  simp only [Function.comp_apply]
  rw [total_eq inv c (Array.mem_toList_iff.mp hE)]

/-- A captured section's window from the source = its items' slice. -/
theorem window_eq (c : Nat) {E : DevTransfer.Section} (hE : E ∈ capture cap c) (p k : Nat) :
    ObservePages.sectionWindow (cap.source c).machine (cap.source c).acks (cap.source c).accepted c
      ⟨(cap.source c).live, (cap.source c).stable, (cap.source c).liveParts,
        (cap.source c).stableParts⟩ E.name p k = (E.items.toList.drop p).take k := by
  unfold capture at hE
  cases hm : cap.machine with
  | none =>
    rw [hm] at hE
    rw [show (cap.source c).machine = none from hm]
    exact FvapiProof.Store.N26Assembly.sectionWindow_none cap.acks cap.accepted c _ E hE p k
  | some mt =>
    rw [hm] at hE
    obtain ⟨-, hreg⟩ := source_ok inv c mt hm
    rw [show (cap.source c).machine = some mt from hm, hreg]
    exact FvapiProof.Store.N26Assembly.sectionWindow_some mt (inv mt hm) cap.acks cap.accepted c
      E hE p k

/-- A captured section is windowed, one view per item. -/
theorem windowed (c : Nat) {E : DevTransfer.Section} (hE : E ∈ capture cap c) :
    ∃ L, Windowed (cap.source c) c E.name L ∧ L.length = E.items.size := by
  have hcap : AllCaptured (cap.source c) (eager cap .null 0 c) :=
    FvapiProof.Store.N26Lazy.allCaptured_start _ _ rfl
  obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hE
  obtain ⟨L, hL⟩ := FvapiProof.Store.N26Batch.held_windowed (e := eager cap .null 0 c)
    (source_ok inv c) hcap hi
  have hL : Windowed (cap.source c) c E.name L := by
    have hname : (eager cap .null 0 c).sections[i].name = E.name := by rw [← hget]; rfl
    rw [hname] at hL
    exact hL
  refine ⟨L, hL, ?_⟩
  have hv := congrArg (List.map Prod.fst) (hL 0 (L.length + E.items.size))
  rw [List.map_map, show (Prod.fst ∘ rowView) = ObserveRows.Row.build from rfl,
    FvapiProof.Store.N26Rows.sectionRows_build, window_eq inv c hE] at hv
  have hlen := congrArg List.length hv
  simp only [List.drop_zero, List.length_take, List.length_map, Array.length_toList] at hlen
  omega

end

/-! ## Pages from every position -/

/-- A page can start at position `p`: the shipped plan exists. -/
def Starts (src : BatchSrc) (id : String) (total limit p : Nat) : Prop :=
  (ObservePage.sourceBatchPlan src.source id src.name src.chunk total p limit src.b).isSome = true

theorem fold_keeps (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (rs : List ObserveRows.Row) (c : ObservePage.Carry), c.best.isSome = true →
    (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).best.isSome = true
  | [], _, h => h
  | r :: rs, c, h => by
    rw [List.foldl_cons]
    apply fold_keeps id name total position limit attached rs
    obtain ⟨m, d, hh, bb, -, -, hcase⟩ :=
      FvapiProof.Store.N26Batch.step_spec id name total position limit attached c r
    rcases hcase with ⟨-, -, hF⟩ | ⟨-, hF⟩ <;> rw [hF]
    · rfl
    · exact h

/-- A row whose own page fits: the carried count starts at 1. -/
theorem step_first (id name : String) (total p limit : Nat) (r : ObserveRows.Row)
    (h : (ObservePage.costAt id name total p (hasPart r) 1 (0 + r.width)
        (ObservePage.addPart p 1 0 0 r.part?).1 (ObservePage.addPart p 1 0 0 r.part?).2).1 ≤ limit ∧
      (ObservePage.costAt id name total p (hasPart r) 1 (0 + r.width)
        (ObservePage.addPart p 1 0 0 r.part?).1 (ObservePage.addPart p 1 0 0 r.part?).2).1 +
      (ObservePage.costAt id name total p (hasPart r) 1 (0 + r.width)
        (ObservePage.addPart p 1 0 0 r.part?).1
        (ObservePage.addPart p 1 0 0 r.part?).2).2 ≤ limit) :
    (ObservePage.Carry.step id name total p limit (hasPart r) ObservePage.Carry.init r).best =
      some 1 := by
  obtain ⟨m, d, hh, bb, hmd, hcb, hcase⟩ :=
    FvapiProof.Store.N26Batch.step_spec id name total p limit (hasPart r) ObservePage.Carry.init r
  have hmd' : ObservePage.addPart p 1 0 0 r.part? = (m, d) := hmd
  have hcb' : ObservePage.costAt id name total p (hasPart r) 1 (0 + r.width) m d = (hh, bb) := hcb
  rw [hmd'] at h
  simp only [hcb'] at h
  rcases hcase with ⟨-, -, hF⟩ | ⟨hn, -⟩
  · rw [hF]
    rfl
  · exact absurd h hn

/-- A row viewed at position `p` whose own page fits ⇒ a page starts at `p`. -/
theorem starts_of_row (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {source : DevTransfer.ObsSource} {chunk : Nat} {name : String}
    {L : List (Value × Option DevTransfer.Part)} (hwin : Windowed source chunk name L)
    (id : String) (limit p : Nat) (hp : p < L.length) (r : ObserveRows.Row)
    (hr : rowView r = L[p])
    (hfit : (ObservePage.Carry.step id name L.length p limit (hasPart r) ObservePage.Carry.init
      r).best = some 1) :
    Starts (rowsOf source chunk name) id L.length limit p := by
  have hpi : DevTransfer.pageItems = 1024 := rfl
  have hw : min (L.length - p) DevTransfer.pageItems ≠ 0 := by omega
  have hsize : min (max 1 DevTransfer.pageItems) (min (L.length - p) DevTransfer.pageItems) =
      min (L.length - p) DevTransfer.pageItems := by omega
  have hrows := hwin p (min (L.length - p) DevTransfer.pageItems)
  have hu := FvapiProof.Store.N26Rows.sectionRows_uniform source.machine source.acks
    source.accepted chunk ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name p
    (min (L.length - p) DevTransfer.pageItems)
  unfold Starts ObservePage.sourceBatchPlan
  simp only [rowsOf, hw, ↓reduceIte, ObserveEmit.BatchSrc.size, hsize, ObserveEmit.readRows,
    Nat.le_refl]
  generalize ObserveRows.sectionRows source.machine source.acks source.accepted chunk
    ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name p
    (min (L.length - p) DevTransfer.pageItems) = rows at hrows hu ⊢
  obtain ⟨w, hw'⟩ : ∃ w, min (L.length - p) DevTransfer.pageItems = w + 1 :=
    ⟨min (L.length - p) DevTransfer.pageItems - 1, by omega⟩
  rw [hw', List.drop_eq_getElem_cons hp, List.take_succ_cons] at hrows
  cases rows with
  | nil => simp at hrows
  | cons r' rest =>
    simp only [List.map_cons, List.cons.injEq] at hrows
    have hv : rowView r = rowView r' := by rw [hr, hrows.1]
    have hpart : hasPart r' = hasPart r := by
      rw [FvapiProof.Store.N26Batch.hasPart_eq, FvapiProof.Store.N26Batch.hasPart_eq]
      exact congrArg (fun v => v.2.isSome) hv.symm
    have hany : (r' :: rest).any hasPart = hasPart r := by
      rw [← hpart, List.any_cons]
      rcases hu with hn | hs
      · have h0 : ∀ q ∈ r' :: rest, hasPart q = false := fun q hq => by
          rw [FvapiProof.Store.N26Batch.hasPart_eq, hn q hq]
          rfl
        rw [h0 r' (by simp), Bool.false_or, List.any_eq_false]
        intro q hq
        simp [h0 q (List.mem_cons_of_mem _ hq)]
      · have h1 : hasPart r' = true := by
          rw [FvapiProof.Store.N26Batch.hasPart_eq]
          exact hs r' (by simp)
        rw [h1, Bool.true_or]
    rw [Option.isSome_map, hany, List.foldl_cons,
      ← FvapiProof.Store.N26Batch.step_congr shape id name L.length p limit (hasPart r)
        ObservePage.Carry.init hv]
    apply fold_keeps
    rw [hfit]
    rfl

theorem reaches_iff (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {source : DevTransfer.ObsSource} {chunk : Nat} {name : String}
    {L : List (Value × Option DevTransfer.Part)} (hwin : Windowed source chunk name L)
    (id : String) (limit p : Nat) (hp : p < L.length) (r : ObserveRows.Row)
    (hr : rowView r = L[p]) :
    reaches (rowsOf source chunk name) id L.length limit p r = true ↔
      Starts (rowsOf source chunk name) id L.length limit p := by
  unfold reaches
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact starts_of_row shape hwin id limit p hp r hr (step_first id name L.length p limit r h)
    · exact h
  · exact fun h => Or.inr h

theorem allReach_iff (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {source : DevTransfer.ObsSource} {chunk : Nat} {name : String}
    {L : List (Value × Option DevTransfer.Part)} (hwin : Windowed source chunk name L)
    (id : String) (limit : Nat) :
    ∀ (rs : List ObserveRows.Row) (p : Nat), rs.map rowView = (L.drop p).take rs.length →
      p + rs.length ≤ L.length →
      (allReach (rowsOf source chunk name) id L.length limit p rs = true ↔
        ∀ i, p ≤ i → i < p + rs.length → Starts (rowsOf source chunk name) id L.length limit i)
  | [], p, _, _ => by
    simp only [allReach, List.length_nil, Nat.add_zero, true_iff]
    intro i h1 h2
    omega
  | r :: rs, p, hv, hlen => by
    simp only [List.length_cons] at hv hlen ⊢
    have hp : p < L.length := by omega
    rw [List.drop_eq_getElem_cons hp, List.take_succ_cons, List.map_cons, List.cons.injEq] at hv
    rw [allReach, Bool.and_eq_true, reaches_iff shape hwin id limit p hp r hv.1,
      allReach_iff shape hwin id limit rs (p + 1) hv.2 (by omega)]
    constructor
    · rintro ⟨h0, h1⟩ i hi1 hi2
      by_cases e : i = p
      · exact e ▸ h0
      · exact h1 i (by omega) (by omega)
    · intro h
      exact ⟨h p (Nat.le_refl _) (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

theorem pagesFrom_iff (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {source : DevTransfer.ObsSource} {chunk : Nat} {name : String}
    {L : List (Value × Option DevTransfer.Part)} (hwin : Windowed source chunk name L)
    (id : String) (limit : Nat) :
    ∀ (fuel q n : Nat), n ≤ fuel → q + n ≤ L.length →
      (pagesFrom (rowsOf source chunk name) id L.length limit q n = true ↔
        ∀ i, q ≤ i → i < q + n → Starts (rowsOf source chunk name) id L.length limit i)
  | 0, q, n, hf, _ => by
    have h0 : n = 0 := by omega
    subst h0
    rw [pagesFrom]
    simp only [↓reduceDIte, true_iff]
    intro i h1 h2
    omega
  | fuel + 1, q, n, hf, hq => by
    by_cases h0 : n = 0
    · subst h0
      rw [pagesFrom]
      simp only [↓reduceDIte, true_iff]
      intro i h1 h2
      omega
    · have h1 := (rowsOf source chunk name).size_pos h0
      have h2 := (rowsOf source chunk name).size_le n
      have hv : (readRows q ((rowsOf source chunk name).size n) (rowsOf source chunk name)).map
          rowView = (L.drop q).take ((rowsOf source chunk name).size n) := hwin q _
      have hlen : (readRows q ((rowsOf source chunk name).size n)
          (rowsOf source chunk name)).length = (rowsOf source chunk name).size n := by
        rw [← List.length_map (f := rowView), hv, List.length_take, List.length_drop]
        omega
      rw [pagesFrom]
      simp only [h0, ↓reduceDIte, Bool.and_eq_true]
      rw [allReach_iff shape hwin id limit _ q (by rw [hlen]; exact hv) (by rw [hlen]; omega),
        pagesFrom_iff shape hwin id limit fuel _ _ (by omega) (by omega), hlen]
      constructor
      · rintro ⟨ha, hb⟩ i hi1 hi2
        by_cases e : i < q + (rowsOf source chunk name).size n
        · exact ha i hi1 e
        · exact hb i (by omega) (by omega)
      · intro h
        exact ⟨fun i hi1 hi2 => h i hi1 (by omega), fun i hi1 hi2 => h i (by omega) (by omega)⟩

/-- A page starts at a captured section's position exactly when the frozen section has one there. -/
theorem starts_iff (shape : FvapiSpec.Store.Formats.Sha256Output32) {cap : Capture}
    (inv : ∀ mt, cap.machine = some mt → RuntimeInv mt.persistence.core) {c : Nat} (hc : 0 < c)
    (hmax : c ≤ maxNumber) {E : DevTransfer.Section} (hE : E ∈ capture cap c) (request : Value)
    (l limit p : Nat) :
    Starts (rowsOf (cap.source c) c E.name) cap.id E.items.size limit p ↔
      (contractPage (eager cap request l c) E p limit).isSome = true := by
  obtain ⟨L, hwin, -⟩ := windowed inv c hE
  have hlen : (ObserveRows.sectionRows (cap.source c).machine (cap.source c).acks
      (cap.source c).accepted c ⟨(cap.source c).live, (cap.source c).stable,
        (cap.source c).liveParts, (cap.source c).stableParts⟩ E.name p
      (min (E.items.size - p) DevTransfer.pageItems)).length ≤
        min (E.items.size - p) DevTransfer.pageItems := by
    rw [← List.length_map (f := rowView), hwin p _, List.length_take]
    exact Nat.min_le_left _ _
  have h1 := FvapiProof.Store.N26Batch.sourceBatchPlan_pageItems (cap.source c) cap.id E.name c
    E.items.size p limit hlen
  have h2 := FvapiProof.Store.N26Rows.sourceRowsPlan_denote shape (cap.source c) cap.id E.name c
    E.items.size p limit
  have h3 := FvapiProof.Store.N26Lazy.sourcePage_frozen shape (cap.source c)
    (eager cap request l c) hc hmax (source_ok inv c) E hE p limit
  have e1 := congrArg Option.isSome h1
  have e2 := congrArg Option.isSome h2
  rw [Option.isSome_map, Option.isSome_map] at e1
  rw [Option.isSome_map] at e2
  unfold Starts
  rw [show (ObservePage.sourceBatchPlan (rowsOf (cap.source c) c E.name).source cap.id
      (rowsOf (cap.source c) c E.name).name (rowsOf (cap.source c) c E.name).chunk E.items.size p
      limit (rowsOf (cap.source c) c E.name).b).isSome =
      (ObservePage.sourceBatchPlan (cap.source c) cap.id E.name c E.items.size p limit
        DevTransfer.pageItems).isSome from rfl, e1, e2]
  rw [← h3]
  rfl

/-- The empty last page's header, counted. -/
theorem end_iff (t : DevTransfer.Transfer) (E : DevTransfer.Section) (limit : Nat) :
    frozenFits t E E.items.size limit 0 = true ↔
      ObservePage.headerBase t.id E.name E.items.size E.items.size 0 ≤ limit := by
  unfold frozenFits
  rw [FvapiProof.Store.N26Lazy.pageValue_eq t E E.items.size 0 0 (Nat.le_refl _),
    FvapiProof.Store.N26Lazy.pageAtts_eq E E.items.size 0 0 (Nat.le_refl _)]
  simp only [List.take_zero, ObservePage.pageAtts, List.zipIdx_nil, List.map_nil]
  rw [FvapiProof.Store.N26Page.windowPageCost]
  simp [listSize]

/-- Every page a client can ask of a frozen section fits: one from each item, the empty last one. -/
def Pages (t : DevTransfer.Transfer) (E : DevTransfer.Section) (limit : Nat) : Prop :=
  frozenFits t E E.items.size limit 0 = true ∧
    ∀ p, p < E.items.size → (contractPage t E p limit).isSome = true

theorem sectionFits_iff (shape : FvapiSpec.Store.Formats.Sha256Output32) {cap : Capture}
    (inv : ∀ mt, cap.machine = some mt → RuntimeInv mt.persistence.core) {c : Nat} (hc : 0 < c)
    (hmax : c ≤ maxNumber) {E : DevTransfer.Section} (hE : E ∈ capture cap c) (request : Value)
    (l limit : Nat) :
    sectionFits (cap.source c) cap.id limit c E.name = true ↔
      Pages (eager cap request l c) E limit := by
  obtain ⟨L, hwin, hL⟩ := windowed inv c hE
  have hfrom := pagesFrom_iff shape hwin cap.id limit E.items.size 0 E.items.size
    (Nat.le_refl _) (by omega)
  rw [hL] at hfrom
  unfold sectionFits Pages
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [total_eq inv c hE, hfrom, end_iff]
  refine and_congr Iff.rfl ⟨fun h p hp => ?_, fun h i _ hi => ?_⟩
  · exact (starts_iff shape inv hc hmax hE request l limit p).mp (h p (Nat.zero_le _) (by omega))
  · exact (starts_iff shape inv hc hmax hE request l limit i).mpr (h i (by omega))

/-! ## The descriptor's size -/

theorem intSize_nat (n : Nat) : intSize (n : Int) = (Nat.toDigits 10 n).length := by
  unfold intSize
  rw [ite_eq_right (by omega), Nat.zero_add]
  rfl

theorem digits_mono {a b : Nat} (h : a ≤ b) : intSize (a : Int) ≤ intSize (b : Int) := by
  rw [intSize_nat, intSize_nat]
  have hpos : 0 < (Nat.toDigits 10 b).length := Nat.length_toDigits_pos
  rw [Nat.length_toDigits_le_iff (by decide) hpos]
  exact Nat.lt_of_le_of_lt h
    ((Nat.length_toDigits_le_iff (by decide) hpos).mp (Nat.le_refl _))

theorem digits_eq {n k : Nat} (hlow : k = 0 ∨ 10 ^ k ≤ n) (hhigh : n < 10 ^ (k + 1)) :
    intSize (n : Int) = k + 1 := by
  rw [intSize_nat]
  have h1 := (Nat.length_toDigits_le_iff (b := 10) (n := n) (k := k + 1) (by decide)
    (by omega)).mpr hhigh
  have h2 : 0 < (Nat.toDigits 10 n).length := Nat.length_toDigits_pos
  rcases hlow with h0 | h0
  · omega
  · by_cases hk : 0 < k
    · have h3 : ¬ (Nat.toDigits 10 n).length ≤ k := fun hle =>
        absurd ((Nat.length_toDigits_le_iff (by decide) hk).mp hle) (by omega)
      omega
    · omega

/-- Chunk sizes down to the next smaller width have one width. -/
theorem digits_band {c c' : Nat} (hc : c ≤ 99999) (h : c' ≤ c)
    (hb : below c < c') : intSize (c' : Int) = intSize (c : Int) := by
  have key : ∀ k : Nat, (k = 0 ∨ 10 ^ k ≤ c') → c < 10 ^ (k + 1) →
      intSize (c' : Int) = intSize (c : Int) := fun k hl hh => by
    rw [digits_eq hl (Nat.lt_of_le_of_lt h hh),
      digits_eq (hl.imp_right fun x => Nat.le_trans x h) hh]
  unfold below at hb
  split at hb
  · exact key 4 (Or.inr (by omega)) (by omega)
  · split at hb
    · exact key 3 (Or.inr (by omega)) (by omega)
    · split at hb
      · exact key 2 (Or.inr (by omega)) (by omega)
      · split at hb
        · exact key 1 (Or.inr (by omega)) (by omega)
        · exact key 0 (Or.inl rfl) (by omega)

theorem entry_mono (name : String) {a b : Nat} (h : a ≤ b) :
    printSize (entry name a) ≤ printSize (entry name b) := by
  unfold entry
  rw [printSize_object, printSize_object]
  have := digits_mono h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, memberSize, printSize,
    List.length_cons, List.length_nil]
  omega

theorem entries_mono (f g : String → Nat) : ∀ (l : List String), (∀ n ∈ l, f n ≤ g n) →
    listSize ((l.map fun n => (n, f n)).map fun t => entry t.1 t.2) ≤
      listSize ((l.map fun n => (n, g n)).map fun t => entry t.1 t.2) := by
  intro l h
  have key : ∀ (l : List String), (∀ n ∈ l, f n ≤ g n) →
      (l.map fun n => printSize (entry n (f n))).sum ≤
        (l.map fun n => printSize (entry n (g n))).sum := by
    intro l
    induction l with
    | nil => intro _; exact Nat.le_refl _
    | cons n l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (entry_mono n (h n (by simp)))
        (ih fun m hm => h m (List.mem_cons_of_mem _ hm))
  rw [listSize_closed, listSize_closed]
  simp only [List.map_map, Function.comp_def, List.length_map]
  exact Nat.add_le_add_right (key l h) _

theorem descriptor_size (cap : Capture) : ∃ A, ∀ c ts, printSize (descriptor cap c ts) =
    A + intSize (c : Int) + listSize (ts.map fun t => entry t.1 t.2) := by
  have key : ∀ (rest : List (String × Value)), ∃ A, ∀ (c : Nat) (ts : List (String × Nat)),
      printSize (Value.object (("transfer", Value.object [("id", .str cap.id),
        ("kind", .str "observation"), ("chunk_bytes", .int c),
        ("sections", .arr (ts.map fun t => entry t.1 t.2))]) :: rest)) =
      A + intSize (c : Int) + listSize (ts.map fun t => entry t.1 t.2) := by
    intro rest
    refine ⟨2 + strSize "transfer" + 1 + 2 + (strSize "id" + 1 + printSize (.str cap.id)) +
      (strSize "kind" + 1 + printSize (.str "observation")) + (strSize "chunk_bytes" + 1) +
      (strSize "sections" + 1 + 2) + 3 + (rest.map memberSize).sum + rest.length, fun c ts => ?_⟩
    rw [printSize_object, List.map_cons, List.sum_cons, List.length_cons,
      show memberSize ("transfer", Value.object [("id", .str cap.id),
        ("kind", .str "observation"), ("chunk_bytes", .int c),
        ("sections", .arr (ts.map fun t => entry t.1 t.2))]) = strSize "transfer" + 1 +
        printSize (Value.object [("id", .str cap.id), ("kind", .str "observation"),
          ("chunk_bytes", .int c), ("sections", .arr (ts.map fun t => entry t.1 t.2))]) from rfl,
      printSize_object]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, memberSize,
      List.length_cons, List.length_nil, FvapiProof.Store.N26Page.printSize_arr,
      FvapiProof.Store.N26Size.printSize_int]
    omega
  exact key _

/-! ## The data total grows as the chunk shrinks -/

theorem chunkCount_anti (n : Nat) {c c' : Nat} (h0 : 0 < c') (h : c' ≤ c) :
    ObservePages.chunkCount n c ≤ ObservePages.chunkCount n c' := by
  unfold ObservePages.chunkCount
  by_cases hn : n = 0
  · simp [hn]
  · have hc : c ≠ 0 := by omega
    have hc' : c' ≠ 0 := by omega
    simp only [hn, hc, hc', or_self, ↓reduceIte]
    have h1 : n ≤ (n + c' - 1) / c' * c' := by
      have hd := Nat.div_add_mod (n + c' - 1) c'
      have hm := Nat.mod_lt (n + c' - 1) h0
      rw [Nat.mul_comm] at hd
      omega
    have h2 : (n + c' - 1) / c' * c' ≤ (n + c' - 1) / c' * c := Nat.mul_le_mul_left _ h
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    omega

open FvapiProof.Store.N26Size (sortedLive sortedFiles)
open FvapiProof.Store.N26Sections (stables pendingImgs)

/-- The captured file images, in files order. -/
def images (cap : Capture) : List Inode :=
  match cap.machine with
  | none => []
  | some m => sortedLive m.persistence.core.project ++
      stables (sortedFiles m.persistence.core.project) ++
      pendingImgs (sortedFiles m.persistence.core.project)

section
variable {cap : Capture} (inv : ∀ mt, cap.machine = some mt → RuntimeInv mt.persistence.core)
include inv

theorem data_total (c : Nat) : total (cap.source c) c "data" =
    ((images cap).map fun f => ObservePages.chunkCount f.bytes.length c).sum := by
  unfold total images
  cases hm : cap.machine with
  | none =>
    rw [show (cap.source c).machine = none from hm]
    rfl
  | some mt =>
    obtain ⟨-, hreg⟩ := source_ok inv c mt hm
    rw [show (cap.source c).machine = some mt from hm, hreg]
    show (ObservePages.regionsOf mt.persistence.core c).liveParts +
      (ObservePages.regionsOf mt.persistence.core c).stableParts +
      Fvapi.Store.ObserveWindow.tableTotal mt.persistence.core.files
        (fun _ bucket => ObservePages.pendingChunks c bucket) = _
    have wf := mt.persistence.wf
    have s := (inv mt hm).single
    rw [show (ObservePages.regionsOf mt.persistence.core c).liveParts = _ from
        FvapiProof.Store.N26Totals.liveParts_total wf s c,
      show (ObservePages.regionsOf mt.persistence.core c).stableParts = _ from
        FvapiProof.Store.N26Totals.stableParts_total s c,
      FvapiProof.Store.N26Totals.pendingParts_total s c]
    simp only [FvapiProof.Store.N26Data.dataTriples_entries_length, List.map_append,
      List.sum_append]

theorem total_mono {c c' : Nat} (h0 : 0 < c') (h : c' ≤ c) : ∀ name ∈ names,
    total (cap.source c) c name ≤ total (cap.source c') c' name := by
  intro name hname
  by_cases hd : name = "data"
  · subst hd
    rw [data_total inv, data_total inv]
    generalize images cap = l
    induction l with
    | nil => exact Nat.le_refl _
    | cons f l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (chunkCount_anti _ h0 h) ih
  · obtain ⟨E, hE, rfl⟩ := name_section cap c hname
    rw [total_eq inv c hE, total_eq inv c' (capture_plain cap c c' hE hd)]
    exact Nat.le_refl _

end

/-- A reply around a descriptor: an object, its completed header's size a constant past the
descriptor's. -/
structure Wraps (wrap : Value → Value) : Prop where
  whole : ∀ v, ∃ h, DevProtocol.completeHeader (wrap v) = .ok h
  size : ∃ K, ∀ v, replySize (wrap v) = K + printSize v

/-- Within one width of the chunk size a smaller one leaves the descriptor no smaller. -/
theorem descriptor_band {cap : Capture}
    (inv : ∀ mt, cap.machine = some mt → RuntimeInv mt.persistence.core) {wrap : Value → Value}
    (hw : Wraps wrap) (byteLimit limit : Nat) {c c' : Nat} (hc : c ≤ 99999) (h0 : 0 < c')
    (h : c' ≤ c) (hb : below c < c')
    (hfit : descriptorFits cap byteLimit limit wrap c' = true) :
    descriptorFits cap byteLimit limit wrap c = true := by
  obtain ⟨A, hA⟩ := descriptor_size cap
  obtain ⟨K, hK⟩ := hw.size
  have hlist := entries_mono (total (cap.source c) c) (total (cap.source c') c') names
    (total_mono inv h0 h)
  have hdig := digits_band hc h hb
  unfold descriptorFits at hfit ⊢
  simp only [decide_eq_true_eq, hK, hA, totals] at hfit ⊢
  omega

/-! ## Where the search starts -/

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) : ∀ (l : List α) (b : β), P b →
    (∀ b x, x ∈ l → P b → P (f b x)) → P (l.foldl f b)
  | [], _, h, _ => h
  | x :: l, b, h, hs => foldl_inv P f l (f b x) (hs b x (by simp) h)
      fun b y hy => hs b y (List.mem_cons_of_mem _ hy)

/-- `m` is no byte or one of the files' lengths. -/
def Length (l : List Inode) (m : Nat) : Prop := m = 0 ∨ ∃ f ∈ l, f.bytes.length = m

theorem longer_length {l : List Inode} (files : List Inode) (m : Nat) (h : Length l m)
    (hs : ∀ f ∈ files, f ∈ l) : Length l (longer m files) := by
  unfold longer
  refine foldl_inv (Length l) _ files m h fun b f hf hb => ?_
  rcases Nat.le_total b f.bytes.length with e | e
  · rw [Nat.max_eq_right e]
    exact Or.inr ⟨f, hs f hf, rfl⟩
  · rw [Nat.max_eq_left e]
    exact hb

theorem entry_mem {κ β : Type} {cmp : κ → κ → Ordering}
    {m : Std.TreeMap κ (List (β × Nat)) cmp} {kb : κ × List (β × Nat)} (hkb : kb ∈ m.toList)
    {e : β × Nat} (he : e ∈ kb.2) : ((kb.1, e.1), e.2) ∈ ModelTables.entries m := by
  rw [FvapiProof.Store.N26Pages.entries_eq_map]
  exact List.mem_map.mpr ⟨(kb.1, e), List.mem_flatMap.mpr ⟨kb, hkb, List.mem_map.mpr
    ⟨e, he, rfl⟩⟩, rfl⟩

theorem longest_length {t : ModelTables.Core} (wf : t.WF)
    (s : FvapiProof.Store.N22Unique.Singletons t) :
    Length (sortedLive t.project ++ stables (sortedFiles t.project) ++
      pendingImgs (sortedFiles t.project)) (longest t) := by
  unfold longest
  rw [Std.TreeMap.foldl_eq_foldl_toList, Std.TreeMap.foldl_eq_foldl_toList]
  refine foldl_inv _ _ _ _ (foldl_inv _ _ _ _ (Or.inl rfl) fun b kb hkb hb => ?_)
    fun b kb hkb hb => ?_
  · refine longer_length _ _ hb fun f hf => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [FvapiProof.Store.N26Build.sortedLive_eq wf s]
    exact List.mem_map.mpr ⟨_, entry_mem hkb he, rfl⟩
  · obtain ⟨k, bucket⟩ := kb
    cases bucket with
    | nil => exact hb
    | cons e rest =>
      obtain ⟨slot, n⟩ := e
      have hw : ModelTables.Core.fileValue ((k, slot), n) ∈ sortedFiles t.project := by
        rw [FvapiProof.Store.N26Build.sortedFiles_eq s]
        exact List.mem_map.mpr ⟨_, entry_mem hkb (e := (slot, n)) (by simp), rfl⟩
      refine longer_length _ _ (longer_length _ _ hb fun f hf => ?_) fun f hf => ?_
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        exact List.mem_filterMap.mpr ⟨_, hw, Option.mem_toList.mp hf⟩
      · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hw, ?_⟩)
        rw [List.zipIdx_map_fst]
        simpa [ModelTables.Core.fileValue, Hist.toList_def] using hf

theorem fileEntries_mem {f : Inode} : ∀ (n : Nat) (l : List Inode), f ∈ l →
    ∃ m, FvapiProof.Store.N26Sections.fileEntry m f ∈ FvapiProof.Store.N26Sections.fileEntries n l
  | n, a :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n, by simp [FvapiProof.Store.N26Sections.fileEntries]⟩
    · obtain ⟨m, hm⟩ := fileEntries_mem (n + 1) l h
      exact ⟨m, List.mem_cons_of_mem _ hm⟩

/-- A file's first part at chunk size `c`: `min c` its length. -/
theorem first_part {files : List (String × List UInt8 × Nat)} {id : String} {bytes : List UInt8}
    (h : (id, bytes, bytes.length) ∈ files) {c : Nat} (hc : 0 < c) (hb : 0 < bytes.length) :
    ∃ x ∈ FvapiProof.Store.N26Data.dataTriples files c, x.2.2.2 = min c bytes.length := by
  refine ⟨(id, 0 * c, (bytes.drop (0 * c), min c (bytes.length - 0 * c))), ?_, by simp⟩
  refine List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr
    ⟨FvapiProof.Store.N26Data.chunkAt bytes bytes.length c 0, ?_, rfl⟩⟩
  have hne : ¬ (bytes.length = 0 ∨ c = 0) := by omega
  have hle : c ≤ bytes.length + c - 1 := by omega
  rw [FvapiProof.Store.N26Data.chunks_eq]
  dsimp only
  rw [ite_eq_right hne]
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.div_pos hle hc), rfl⟩

/-- The captured `data` section's parts: the files' parts in order. -/
theorem data_parts {cap : Capture} {c : Nat} {E : DevTransfer.Section} (hE : E ∈ capture cap c)
    (hd : E.name = "data") {mt : ModelIO.Machine} (hm : cap.machine = some mt) :
    E.parts.toList = (FvapiProof.Store.N26Data.dataTriples
      (FvapiProof.Store.N26Data.frozenFiles mt.persistence.core).toList c).map (·.2.2) := by
  unfold capture at hE
  rw [hm, Option.map_some, FvapiProof.Store.N26Sections.sections_some] at hE
  unfold FvapiProof.Store.N26Sections.sectionsR at hE
  simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  all_goals (try (simp at hd; done))
  show (DevTransfer.dataSection _ c).2.toList = _
  rw [FvapiProof.Store.N26Data.dataSection_eq, List.toList_toArray]
  rfl

theorem strSize_hex32 (n : Nat) : strSize (DevTransfer.hex32 n) = 34 := by
  unfold DevTransfer.hex32
  rw [strSize_hex]
  simp [ByteArray.size]

theorem intSize_pos (n : Nat) : 1 ≤ intSize (n : Int) := by
  rw [intSize_nat]
  exact Nat.length_toDigits_pos

theorem meta_least (n b : Nat) : ObservePage.metaBytes 1 0 ≤ ObservePage.metaBytes n b := by
  unfold ObservePage.metaBytes
  rw [printSize_object, printSize_object]
  have h := intSize_pos b
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, memberSize,
    List.length_cons, List.length_nil, FvapiProof.Store.N26Size.printSize_int,
    show ∀ s : String, printSize (.str s) = strSize s from fun _ => rfl, strSize_hex32]
  have h0 : intSize ((0 : Nat) : Int) = 1 := rfl
  omega

theorem header_least (id name : String) (total p count : Nat) :
    ObservePage.headerBase id name 0 0 0 ≤ ObservePage.headerBase id name total p count := by
  rw [FvapiProof.Store.N26Page.headerBase_eq, FvapiProof.Store.N26Page.headerBase_eq]
  unfold ObservePage.pageValueOf
  rw [printSize_object, printSize_object]
  have h1 := intSize_pos total
  have h2 := intSize_pos p
  have h0 : intSize ((0 : Nat) : Int) = 1 := rfl
  simp only [Nat.not_lt_zero, ↓reduceIte, List.append_nil, List.map_append, List.sum_append,
    List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, memberSize,
    List.length_cons, List.length_nil, FvapiProof.Store.N26Size.printSize_int]
  omega

/-- A page that starts at a `data` part has room for that part. -/
theorem part_room (shape : FvapiSpec.Store.Formats.Sha256Output32) (t : DevTransfer.Transfer)
    {E : DevTransfer.Section} (hd : E.name = "data") (hparts : FvapiProof.Store.N26Lazy.PartsOK E)
    {p : Nat} (hp : p < E.parts.size) (limit : Nat)
    (h : (contractPage t E p limit).isSome = true) :
    least t.id + E.parts[p].2 ≤ limit := by
  have hsize : E.parts.size = E.items.size := by
    rcases hparts with h0 | ⟨h1, -⟩
    · rw [h0] at hp
      simp at hp
    · exact h1
  have hpi : DevTransfer.pageItems = 1024 := rfl
  have hle : ¬ E.items.size ≤ p := by omega
  unfold contractPage at h
  simp only [hle, ↓reduceIte, Option.isSome_map] at h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨-, hs⟩ := FvapiProof.Store.N26Page.lastFit_spec (frozenFits t E p limit) 1
    (min (E.items.size - p) DevTransfer.pageItems) none
  rcases hs k hk with ⟨h0, -⟩ | ⟨hk1, hk2, hfit, -⟩
  · cases h0
  · rw [← FvapiProof.Store.N26Lazy.fitsW_frozen shape t E hparts p limit
      (min (E.items.size - p) DevTransfer.pageItems) k hk1 (by omega) (Nat.min_le_left _ _)] at hfit
    obtain ⟨w, hw⟩ : ∃ w, min (E.items.size - p) DevTransfer.pageItems = w + 1 :=
      ⟨min (E.items.size - p) DevTransfer.pageItems - 1, by omega⟩
    have hpl : p < E.parts.toList.length := by rw [Array.length_toList]; exact hp
    have hP : (E.parts.toList.drop p).take (min (E.items.size - p) DevTransfer.pageItems) =
        E.parts[p] :: (E.parts.toList.drop (p + 1)).take w := by
      rw [hw, List.drop_eq_getElem_cons hpl, List.take_succ_cons, Array.getElem_toList]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hP] at hfit
    unfold FvapiProof.Store.N26Page.fitsW ObservePage.costAt at hfit
    simp only [List.take_succ_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
      List.isEmpty_cons, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hfit
    have h1 := header_least t.id E.name E.items.size p (j + 1)
    have h2 := meta_least (p + 0 + 1) E.parts[p].2
    unfold least
    rw [hd] at h1
    rw [hd] at hfit
    omega

theorem top_le (cap : Capture) (limit : Nat) : top cap limit ≤ DevTransfer.chunkBytes := by
  unfold top
  cases cap.machine <;> dsimp only <;> split <;>
    first | exact Nat.min_le_left _ _ | exact Nat.le_refl _

theorem top_out (shape : FvapiSpec.Store.Formats.Sha256Output32) {cap : Capture}
    (inv : ∀ mt, cap.machine = some mt → RuntimeInv mt.persistence.core) (limit : Nat) {c : Nat}
    (hc : c ≤ DevTransfer.chunkBytes) (h : top cap limit < c) :
    ¬ sectionFits (cap.source c) cap.id limit c "data" = true := by
  intro hfit
  have hmax : c ≤ maxNumber := Nat.le_trans hc (by decide)
  have hc0 : 0 < c := by omega
  obtain ⟨E, hE, hname⟩ := name_section cap c (name := "data") (by decide)
  rw [← hname, sectionFits_iff shape inv hc0 hmax hE .null 0 limit] at hfit
  unfold top at h
  cases hm : cap.machine with
  | none =>
    rw [hm] at h
    simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at h
    omega
  | some mt =>
    rw [hm] at h
    dsimp only at h
    split at h
    · rename_i hcond
      have hlen := longest_length mt.persistence.wf (inv mt hm).single
      rcases hlen with h0 | ⟨f, hf, hflen⟩
      · omega
      · have hentry : ∃ id, (id, f.bytes, f.bytes.length) ∈
            (FvapiProof.Store.N26Data.frozenFiles mt.persistence.core).toList := by
          unfold FvapiProof.Store.N26Data.frozenFiles
          simp only [Array.toList_append, List.mem_append]
          simp only [List.mem_append] at hf
          rcases hf with (hf | hf) | hf
          · obtain ⟨m, hm⟩ := fileEntries_mem 1 _ hf
            exact ⟨_, Or.inl (Or.inl hm)⟩
          · obtain ⟨m, hm⟩ := fileEntries_mem _ _ hf
            exact ⟨_, Or.inl (Or.inr hm)⟩
          · obtain ⟨m, hm⟩ := fileEntries_mem _ _ hf
            exact ⟨_, Or.inr hm⟩
        obtain ⟨id, hid⟩ := hentry
        obtain ⟨x, hx, hxlen⟩ := first_part hid hc0 (by omega)
        have hpart : x.2.2 ∈ E.parts.toList := by
          rw [data_parts hE hname hm]
          exact List.mem_map.mpr ⟨x, hx, rfl⟩
        obtain ⟨p, hp, hget⟩ := List.getElem_of_mem hpart
        have hp' : p < E.parts.size := by simpa using hp
        have hok := (FvapiProof.Store.N26Lazy.capture_parts _ cap.acks cap.accepted c hc0 hmax E
          hE).2
        have hsz : E.parts.size = E.items.size := by
          rcases hok with h0 | ⟨h1, -⟩
          · rw [h0] at hp'
            simp at hp'
          · exact h1
        have hroom := part_room shape (eager cap .null 0 c) hname hok hp' limit
          (hfit.2 p (by omega))
        have hval : E.parts[p].2 = min c f.bytes.length := by
          rw [← Array.getElem_toList, hget, hxlen]
        rw [hval, show (eager cap .null 0 c).id = cap.id from rfl] at hroom
        omega
    · omega

/-! ## The choice -/

theorem search_spec (d p : Nat → Bool) (bound : Nat)
    (hband : ∀ c c', c ≤ bound → 0 < c' → c' ≤ c → below c < c' → d c' = true → d c = true) :
    ∀ (fuel c : Nat), c ≤ fuel → c ≤ bound →
      match search d p c with
      | some r => 0 < r ∧ r ≤ c ∧ d r = true ∧ p r = true ∧
          ∀ c', r < c' → c' ≤ c → ¬ (d c' = true ∧ p c' = true)
      | none => ∀ c', 0 < c' → c' ≤ c → ¬ (d c' = true ∧ p c' = true)
  | 0, c, hf, _ => by
    have h0 : c = 0 := by omega
    subst h0
    rw [search]
    simp only [↓reduceDIte]
    intro c' h1 h2
    omega
  | fuel + 1, c, hf, hb => by
    -- a verdict from `c₁ < c` down, none between fitting
    have extend : ∀ c₁, c₁ < c → (∀ c', c₁ < c' → c' ≤ c → ¬ (d c' = true ∧ p c' = true)) →
        (match search d p c₁ with
          | some r => 0 < r ∧ r ≤ c ∧ d r = true ∧ p r = true ∧
              ∀ c', r < c' → c' ≤ c → ¬ (d c' = true ∧ p c' = true)
          | none => ∀ c', 0 < c' → c' ≤ c → ¬ (d c' = true ∧ p c' = true)) := by
      intro c₁ hlt hgap
      have ih := search_spec d p bound hband fuel c₁ (by omega) (by omega)
      cases hs : search d p c₁ with
      | some r =>
        rw [hs] at ih
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih
        refine ⟨h1, by omega, h3, h4, fun c' hr hc' => ?_⟩
        by_cases e : c' ≤ c₁
        · exact h5 c' hr e
        · exact hgap c' (by omega) hc'
      | none =>
        rw [hs] at ih
        intro c' h0 hc'
        by_cases e : c' ≤ c₁
        · exact ih c' h0 e
        · exact hgap c' (by omega) hc'
    rw [search]
    by_cases h0 : c = 0
    · subst h0
      simp only [↓reduceDIte]
      intro c' h1 h2
      omega
    · simp only [h0, ↓reduceDIte]
      cases hd : d c with
      | true =>
        cases hp : p c with
        | true =>
          simp only [↓reduceIte]
          exact ⟨by omega, Nat.le_refl _, hd, hp, fun c' h1 h2 => by omega⟩
        | false =>
          simp only [↓reduceIte, Bool.false_eq_true]
          refine extend (c - 1) (by omega) fun c' h1 h2 => ?_
          have e : c' = c := by omega
          subst e
          rw [hp]
          simp
      | false =>
        simp only [↓reduceIte, Bool.false_eq_true]
        refine extend (below c) (below_lt h0) fun c' h1 h2 hfit => ?_
        have h3 := hband c c' hb (by omega) h2 h1 hfit.1
        rw [hd] at h3
        cases h3

/-- E-A57 §§2–3 at chunk size `c`, on the frozen capture: the held events + the descriptor fit the
observation bytes; the descriptor's complete reply, each section's empty last page and a page from
each of its items fit the frame limit. -/
structure Fits (cap : Capture) (request : Value) (byteLimit : Nat) (wrap : Value → Value)
    (c : Nat) : Prop where
  held : (cap.machine.map (·.eventBytes)).getD 0 +
    (print (descriptor cap c (inventory cap c))).size ≤ byteLimit
  reply : ∃ header, DevProtocol.completeHeader (wrap (descriptor cap c (inventory cap c))) =
    .ok header ∧ (print header).size ≤ min DevTransfer.pageBytes byteLimit
  pages : ∀ E ∈ capture cap c, Pages (eager cap request (min DevTransfer.pageBytes byteLimit) c) E
    (min DevTransfer.pageBytes byteLimit)

section
variable (shape : FvapiSpec.Store.Formats.Sha256Output32) {cap : Capture}
  (inv : ∀ mt, cap.machine = some mt → RuntimeInv mt.persistence.core) {wrap : Value → Value}
  (hw : Wraps wrap)
include shape inv hw

theorem fits_iff (request : Value) (byteLimit : Nat) {c : Nat} (h0 : 0 < c)
    (hc : c ≤ DevTransfer.chunkBytes) :
    Fits cap request byteLimit wrap c ↔
      (descriptorFits cap byteLimit (min DevTransfer.pageBytes byteLimit) wrap c = true ∧
        sectionFits (cap.source c) cap.id (min DevTransfer.pageBytes byteLimit) c "data" = true) ∧
      (names.filter (· != "data")).all (sectionFits (cap.source DevTransfer.chunkBytes) cap.id
        (min DevTransfer.pageBytes byteLimit) DevTransfer.chunkBytes) = true := by
  have hmax : c ≤ maxNumber := Nat.le_trans hc (by decide)
  have hdesc : descriptorFits cap byteLimit (min DevTransfer.pageBytes byteLimit) wrap c = true ↔
      ((cap.machine.map (·.eventBytes)).getD 0 +
          (print (descriptor cap c (inventory cap c))).size ≤ byteLimit ∧
        ∃ header, DevProtocol.completeHeader (wrap (descriptor cap c (inventory cap c))) =
          .ok header ∧ (print header).size ≤ min DevTransfer.pageBytes byteLimit) := by
    unfold descriptorFits
    simp only [decide_eq_true_eq]
    rw [totals_eq inv c, FvapiProof.Json.Size.printSize_eq]
    refine and_congr Iff.rfl ?_
    obtain ⟨header, hh⟩ := hw.whole (descriptor cap c (inventory cap c))
    rw [hh]
    unfold replySize
    rw [hh]
    simp only [FvapiProof.Json.Size.printSize_eq, Except.ok.injEq, exists_eq_left']
  have hdata : ∀ E ∈ capture cap c, E.name = "data" →
      (sectionFits (cap.source c) cap.id (min DevTransfer.pageBytes byteLimit) c "data" = true ↔
        Pages (eager cap request (min DevTransfer.pageBytes byteLimit) c) E
          (min DevTransfer.pageBytes byteLimit)) := fun E hE hd => by
    rw [← hd]
    exact sectionFits_iff shape inv h0 hmax hE request _ _
  have hplain : ∀ E ∈ capture cap c, E.name ≠ "data" →
      (sectionFits (cap.source DevTransfer.chunkBytes) cap.id (min DevTransfer.pageBytes byteLimit)
          DevTransfer.chunkBytes E.name = true ↔
        Pages (eager cap request (min DevTransfer.pageBytes byteLimit) c) E
          (min DevTransfer.pageBytes byteLimit)) := fun E hE hd =>
    sectionFits_iff shape inv (by decide) (by decide)
      (capture_plain cap c DevTransfer.chunkBytes hE hd) request
      (min DevTransfer.pageBytes byteLimit) (min DevTransfer.pageBytes byteLimit)
  rw [hdesc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩
    · obtain ⟨E, hE, hd⟩ := name_section cap c (name := "data") (by decide)
      exact (hdata E hE hd).mpr (h3 E hE)
    · rw [List.all_eq_true]
      intro name hname
      obtain ⟨hmem, hne⟩ := List.mem_filter.mp hname
      obtain ⟨E, hE, rfl⟩ := name_section cap c hmem
      exact (hplain E hE (by simpa using hne)).mpr (h3 E hE)
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun E hE => ?_⟩
    by_cases hd : E.name = "data"
    · exact (hdata E hE hd).mp h3
    · exact (hplain E hE hd).mp (List.all_eq_true.mp h4 E.name
        (List.mem_filter.mpr ⟨name_mem cap c hE, by simpa using hd⟩))

theorem choose_spec (request : Value) (byteLimit : Nat) :
    match choose cap byteLimit wrap with
    | some c => 0 < c ∧ c ≤ DevTransfer.chunkBytes ∧ Fits cap request byteLimit wrap c ∧
        ∀ c', c < c' → c' ≤ DevTransfer.chunkBytes → ¬ Fits cap request byteLimit wrap c'
    | none => ∀ c, 0 < c → c ≤ DevTransfer.chunkBytes → ¬ Fits cap request byteLimit wrap c := by
  have hbound : DevTransfer.chunkBytes ≤ 99999 := by decide
  have htop := top_le cap (min DevTransfer.pageBytes byteLimit)
  unfold choose
  dsimp only
  cases hplain : (names.filter (· != "data")).all (sectionFits
      (cap.source DevTransfer.chunkBytes) cap.id (min DevTransfer.pageBytes byteLimit)
      DevTransfer.chunkBytes) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro c h0 hc hfit
    have := ((fits_iff shape inv hw request byteLimit h0 hc).mp hfit).2
    rw [hplain] at this
    cases this
  | true =>
    simp only [↓reduceIte]
    have hs := search_spec (descriptorFits cap byteLimit (min DevTransfer.pageBytes byteLimit) wrap)
      (fun chunk => sectionFits (cap.source chunk) cap.id (min DevTransfer.pageBytes byteLimit)
        chunk "data") DevTransfer.chunkBytes
      (fun c c' hc h0 hle hb hfit => descriptor_band inv hw byteLimit _ (Nat.le_trans hc hbound) h0
        hle hb hfit) _ _ (Nat.le_refl _) htop
    -- above the start no size fits its longest file's first part
    have above : ∀ c', top cap (min DevTransfer.pageBytes byteLimit) < c' →
        c' ≤ DevTransfer.chunkBytes → ¬ Fits cap request byteLimit wrap c' := fun c' h1 h2 hfit =>
      top_out shape inv _ h2 h1 ((fits_iff shape inv hw request byteLimit (by omega) h2).mp
        hfit).1.2
    cases hr : search (descriptorFits cap byteLimit (min DevTransfer.pageBytes byteLimit) wrap)
        (fun chunk => sectionFits (cap.source chunk) cap.id (min DevTransfer.pageBytes byteLimit)
          chunk "data") (top cap (min DevTransfer.pageBytes byteLimit)) with
    | some r =>
      rw [hr] at hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := hs
      have hr' : r ≤ DevTransfer.chunkBytes := Nat.le_trans h2 htop
      refine ⟨h1, hr', (fits_iff shape inv hw request byteLimit h1 hr').mpr ⟨⟨h3, h4⟩, hplain⟩,
        fun c' hlt hc' hfit => ?_⟩
      by_cases e : c' ≤ top cap (min DevTransfer.pageBytes byteLimit)
      · exact h5 c' hlt e ((fits_iff shape inv hw request byteLimit (by omega) hc').mp hfit).1
      · exact above c' (by omega) hc' hfit
    | none =>
      rw [hr] at hs
      intro c h0 hc hfit
      by_cases e : c ≤ top cap (min DevTransfer.pageBytes byteLimit)
      · exact hs c h0 e ((fits_iff shape inv hw request byteLimit h0 hc).mp hfit).1
      · exact above c (by omega) hc hfit

end

/-! ## The replies around a descriptor -/

theorem wraps_object (pre post : List (String × Value)) (key : String) (hkey : key ≠ "blobs")
    (hpre : ∀ m ∈ pre, m.1 ≠ "blobs") (hpost : ∀ m ∈ post, m.1 ≠ "blobs") :
    Wraps fun v => .object (pre ++ (key, v) :: post) := by
  have hwhole : ∀ v, DevProtocol.completeHeader (.object (pre ++ (key, v) :: post)) =
      .ok (.object (Value.sortMembers (pre ++ (key, v) :: post) ++ [("blobs", .arr [])])) := by
    intro v
    rw [FvapiProof.Store.N26Page.completeHeader_object]
    have perm : (Value.sortMembers (pre ++ (key, v) :: post)).Perm (pre ++ (key, v) :: post) :=
      List.mergeSort_perm _ _
    rw [List.filter_eq_self.mpr fun m hm => ?_]
    · rfl
    · have hm := perm.mem_iff.mp hm
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with h | rfl | h
      · simpa using hpre m h
      · simpa using hkey
      · simpa using hpost m h
  refine ⟨fun v => ⟨_, hwhole v⟩, 2 + (pre.map memberSize).sum + (strSize key + 1) +
    (post.map memberSize).sum + memberSize ("blobs", .arr []) + (pre.length + post.length + 1),
    fun v => ?_⟩
  have perm : (Value.sortMembers (pre ++ (key, v) :: post)).Perm (pre ++ (key, v) :: post) :=
    List.mergeSort_perm _ _
  unfold replySize
  rw [hwhole v]
  dsimp only
  rw [printSize_object, List.map_append, List.sum_append, List.length_append,
    (perm.map memberSize).sum_nat, perm.length_eq]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, List.length_append, List.length_cons, List.length_nil,
    show memberSize (key, v) = strSize key + 1 + printSize v from rfl]
  omega

theorem observe_wraps : Wraps (DevRender.ok "observe") :=
  wraps_object [("op", .str "observe"), ("decision", .str "ok")] [] "result" (by decide)
    (by simp) (by simp)

theorem compactStop_wraps (pending : DevRuntime.Deferred) (machine : ModelIO.Machine)
    (stopId : Nat) (point : PausePoint) :
    Wraps (DevRuntime.ModelOps.compactStop pending machine stopId point) :=
  wraps_object [("op", _), ("decision", _), ("stopped", _)] [("acknowledged_count", _)]
    "observation" (by decide) (by simp) (by simp)

/-! ## The start -/

theorem capture_frontier (cap : Capture) (c : Nat) : ∀ E ∈ capture cap c, E.frontier = 0 := by
  unfold capture
  generalize cap.machine.map (·.map ModelTables.Tables.project) = m
  intro E hE
  cases m with
  | none =>
    rw [FvapiProof.Store.N26Sections.sections_none] at hE
    simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl
  | some m =>
    rw [FvapiProof.Store.N26Sections.sections_some] at hE
    unfold FvapiProof.Store.N26Sections.sectionsR at hE
    simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- The transfer a start holds = the lazy form of the eager one over the frozen capture. -/
theorem held_eq {cap : Capture}
    (inv : ∀ mt, cap.machine = some mt → RuntimeInv mt.persistence.core) (request : Value)
    (limit c : Nat) :
    ({ id := cap.id, kind := "observation", chunkBytes := c,
       sections := ((totals (cap.source c) c).map fun t =>
        (⟨t.1, #[], #[], 0⟩ : DevTransfer.Section)).toArray
       request := request
       start := descriptor cap c (totals (cap.source c) c)
       limit := limit
       source := some (cap.source c)
       totals := ((totals (cap.source c) c).map (·.2)).toArray } : DevTransfer.Transfer) =
      lazyOf (eager cap request limit c) (cap.source c) := by
  rw [totals_eq inv c]
  unfold lazyOf eager inventory
  dsimp only
  congr 1
  · rw [← Array.toList_inj, List.toList_toArray, Array.toList_map, List.map_map]
    refine List.map_congr_left fun E hE => ?_
    have h0 := capture_frontier cap c E (Array.mem_toList_iff.mp hE)
    simp only [Function.comp_apply, h0]
  · rw [← Array.toList_inj, List.toList_toArray, Array.toList_map, List.map_map]
    rfl

section
variable (shape : FvapiSpec.Store.Formats.Sha256Output32) {st s' : DevRuntime.State}
  {request start : Value} {machine : Option ModelIO.Machine} {acks : Hist Acknowledgment}
  {accepted : List String} {byteLimit : Nat} {stopId : Option Nat} {wrap : Value → Value}
  (inv : ∀ mt, machine = some mt → RuntimeInv mt.persistence.core) (hw : Wraps wrap)
include shape inv hw

/-- A start succeeds at the largest chunk size that fits (E-A57 §3) with the eager transfer's
descriptor, holding that transfer's lazy form. -/
theorem start_ok (ran : DevRuntime.startObservation st request machine acks accepted byteLimit
      stopId wrap = .ok (s', start)) :
    ∃ cap : Capture, cap = ⟨DevTransfer.hex32 st.transferNext, machine, acks, accepted, stopId⟩ ∧
      st.transferNext < 2 ^ 128 ∧ ∃ c, 0 < c ∧ c ≤ DevTransfer.chunkBytes ∧
        Fits cap request byteLimit wrap c ∧
        (∀ c', c < c' → c' ≤ DevTransfer.chunkBytes → ¬ Fits cap request byteLimit wrap c') ∧
        start = (eager cap request (min DevTransfer.pageBytes byteLimit) c).start ∧
        s' = { st with
          transfer := some (lazyOf (eager cap request (min DevTransfer.pageBytes byteLimit) c)
            (cap.source c))
          transferNext := st.transferNext + 1 } := by
  refine ⟨_, rfl, ?_⟩
  unfold DevRuntime.startObservation at ran
  by_cases hid : 2 ^ 128 ≤ st.transferNext
  · simp only [hid, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
    cases ran
  · refine ⟨by omega, ?_⟩
    simp only [hid, ↓reduceIte, pure, Except.pure] at ran
    have hspec := choose_spec shape (cap := ⟨DevTransfer.hex32 st.transferNext, machine, acks,
      accepted, stopId⟩) inv hw request byteLimit
    cases hc : choose ⟨DevTransfer.hex32 st.transferNext, machine, acks, accepted, stopId⟩ byteLimit
        wrap with
    | none =>
      rw [hc] at ran
      simp only [throw, throwThe, MonadExceptOf.throw] at ran
      cases ran
    | some c =>
      rw [hc] at ran hspec
      obtain ⟨h0, hle, hfit, hmax⟩ := hspec
      simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      refine ⟨c, h0, hle, hfit, hmax, ?_, ?_⟩
      · rw [totals_eq (cap := ⟨DevTransfer.hex32 st.transferNext, machine, acks, accepted,
          stopId⟩) inv c]
        rfl
      · rw [← held_eq (cap := ⟨DevTransfer.hex32 st.transferNext, machine, acks, accepted,
          stopId⟩) inv]

/-- A start refuses with `diagnostic_id_overflow` on an exhausted id, else with
`observation_limit` — and then no chunk size in [1, 65,536] fits. -/
theorem start_refused {trap : DevRuntime.Trap}
    (ran : DevRuntime.startObservation st request machine acks accepted byteLimit stopId wrap =
      .error trap) :
    (2 ^ 128 ≤ st.transferNext ∧ trap = .capability "diagnostic_id_overflow") ∨
      (st.transferNext < 2 ^ 128 ∧ trap = .capability "observation_limit" ∧
        ∀ c, 0 < c → c ≤ DevTransfer.chunkBytes → ¬ Fits ⟨DevTransfer.hex32 st.transferNext,
          machine, acks, accepted, stopId⟩ request byteLimit wrap c) := by
  unfold DevRuntime.startObservation at ran
  by_cases hid : 2 ^ 128 ≤ st.transferNext
  · simp only [hid, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      Except.error.injEq] at ran
    exact Or.inl ⟨hid, ran.symm⟩
  · refine Or.inr ⟨by omega, ?_⟩
    simp only [hid, ↓reduceIte, pure, Except.pure] at ran
    have hspec := choose_spec shape (cap := ⟨DevTransfer.hex32 st.transferNext, machine, acks,
      accepted, stopId⟩) inv hw request byteLimit
    cases hc : choose ⟨DevTransfer.hex32 st.transferNext, machine, acks, accepted, stopId⟩ byteLimit
        wrap with
    | none =>
      rw [hc] at ran hspec
      simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at ran
      exact ⟨ran.symm, hspec⟩
    | some c =>
      rw [hc] at ran
      cases ran

end

/-! ## Every page of a started transfer -/

open FvapiProof.Store.N26Lazy (frozenPage)
open private Fvapi.Store.DevRuntime.lazyPage Fvapi.Store.DevRuntime.diagnosticPage
  Fvapi.Store.DevRuntime.invalid from Fvapi.Store.DevRuntime

/-- Each section's frontier lies within it and every page a client can ask of it fits the transfer's
limit. -/
def Served (e : DevTransfer.Transfer) : Prop :=
  ∀ i (hi : i < e.sections.size), e.sections[i].frontier ≤ e.sections[i].items.size ∧
    Pages e e.sections[i] (min DevTransfer.pageBytes e.limit)

/-- A held transfer (`HeldLazy`) that has a page for every legal request. -/
def Ready (t : DevTransfer.Transfer) : Prop :=
  ∃ e source, t = lazyOf e source ∧ e.source = none ∧ ChunkOK e ∧ SourceOK source e.chunkBytes ∧
    AllCaptured source e ∧ Served e

theorem Ready.held {t : DevTransfer.Transfer} (h : Ready t) : HeldLazy t := by
  obtain ⟨e, source, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨e, source, h1, h2, h3, h4, h5⟩

/-- A frozen page within its limit. -/
def Within (limit : Nat) (header : Value) (atts : List DevProtocol.Attachment) : Prop :=
  ∃ cost, DevTransfer.pageCost header atts = some cost ∧ cost.1 ≤ limit ∧
    cost.1 + cost.2 ≤ limit

theorem within_of_fits {t : DevTransfer.Transfer} {E : DevTransfer.Section} {p limit j : Nat}
    (h : frozenFits t E p limit j = true) :
    Within limit (frozenPage t E p j).2.1 (frozenPage t E p j).2.2 := by
  unfold frozenFits at h
  unfold Within frozenPage
  split at h
  · rename_i c hc
    exact ⟨c, hc, of_decide_eq_true h⟩
  · cases h

/-- The contract's page from any position up to the section's end: within the limit, ending within
the section. -/
theorem page_exists {t : DevTransfer.Transfer} {E : DevTransfer.Section} {limit p : Nat}
    (hpages : Pages t E limit) (hp : p ≤ E.items.size) :
    ∃ page, contractPage t E p limit = some page ∧ p + page.1 ≤ E.items.size ∧
      Within limit page.2.1 page.2.2 := by
  by_cases h : E.items.size ≤ p
  · have e : p = E.items.size := by omega
    subst e
    refine ⟨frozenPage t E E.items.size 0, ?_, Nat.le_refl _, within_of_fits hpages.1⟩
    simp only [contractPage, Nat.le_refl, ↓reduceIte, Option.map_some]
  · obtain ⟨page, hpage⟩ := Option.isSome_iff_exists.mp (hpages.2 p (by omega))
    refine ⟨page, hpage, ?_⟩
    unfold contractPage at hpage
    simp only [h, ↓reduceIte, Option.map_eq_some_iff] at hpage
    obtain ⟨k, hk, rfl⟩ := hpage
    obtain ⟨-, hs⟩ := FvapiProof.Store.N26Page.lastFit_spec (frozenFits t E p limit) 1
      (min (E.items.size - p) DevTransfer.pageItems) none
    rcases hs k hk with ⟨h0, -⟩ | ⟨hk1, hk2, hfit, -⟩
    · cases h0
    · refine ⟨?_, within_of_fits hfit⟩
      show p + k ≤ E.items.size
      omega

theorem served_set {e : DevTransfer.Transfer} (h : Served e) (i f : Nat)
    (hf : ∀ hi : i < e.sections.size, f ≤ e.sections[i].items.size) :
    Served (setFrontier e i f) := by
  intro j hj
  have hj' : j < e.sections.size := by simpa [setFrontier] using hj
  obtain ⟨h1, h2⟩ := h j hj'
  by_cases hij : i = j
  · subst hij
    have hget : (setFrontier e i f).sections[i] = { e.sections[i] with frontier := f } := by
      simp [setFrontier, getElem!_pos, hj']
    rw [hget]
    exact ⟨hf hj', h2⟩
  · have hget : (setFrontier e i f).sections[j] = e.sections[j] := by
      simp only [setFrontier, Array.set!_eq_setIfInBounds,
        Array.getElem_setIfInBounds_ne hj' hij]
    rw [hget]
    exact ⟨h1, h2⟩

section
variable (shape : FvapiSpec.Store.Formats.Sha256Output32)
include shape

/-- A started transfer is ready. -/
theorem start_ready {st s' : DevRuntime.State} {request start : Value}
    {machine : Option ModelIO.Machine} {acks : Hist Acknowledgment} {accepted : List String}
    {byteLimit : Nat} {stopId : Option Nat} {wrap : Value → Value}
    (inv : ∀ mt, machine = some mt → RuntimeInv mt.persistence.core) (hw : Wraps wrap)
    (ran : DevRuntime.startObservation st request machine acks accepted byteLimit stopId wrap =
      .ok (s', start)) : ∃ t, s'.transfer = some t ∧ Ready t := by
  obtain ⟨cap, rfl, -, c, h0, hc, hfit, -, -, rfl⟩ := start_ok shape inv hw ran
  refine ⟨_, rfl, _, _, rfl, rfl, ⟨h0, hc⟩, source_ok inv c,
    FvapiProof.Store.N26Lazy.allCaptured_start _ _ rfl, fun i hi => ?_⟩
  have hE := Array.getElem_mem hi
  refine ⟨by rw [capture_frontier _ c _ hE]; exact Nat.zero_le _, ?_⟩
  have hlim : min DevTransfer.pageBytes (min DevTransfer.pageBytes byteLimit) =
      min DevTransfer.pageBytes byteLimit := by omega
  have hp := hfit.pages _ hE
  show Pages _ _ (min DevTransfer.pageBytes (min DevTransfer.pageBytes byteLimit))
  rw [hlim]
  exact hp

/-- `header` asks the held transfer for section `i`: the transfer's id, a section it holds, a
position at most that section's frontier. -/
def Asks (t : DevTransfer.Transfer) (header : Value) (i : Nat) : Prop :=
  textAt header "transfer_id" = t.id ∧
    t.sections.findIdx? (fun sect => sect.name == textAt header "section") = some i ∧
    numberAt header "position" ≤ t.sections[i]!.frontier

/-- What a transfer answers to a page request, as next state + frame. Asked for section `i`: the
contract's page over that section of the frozen capture, from the asked position, within the
transfer's limit; the section's frontier rises to the page's end and the transfer stays ready. Asked
for anything else: the typed `invalid`, the state unchanged. -/
def Answer (t : DevTransfer.Transfer) (st : DevRuntime.State) (header : Value)
    (run : DevRuntime.State × Value × List DevProtocol.Attachment) : Prop :=
  ∃ e source, t = lazyOf e source ∧ AllCaptured source e ∧
    ((∃ i, Asks t header i ∧ ∃ hi : i < e.sections.size, ∃ page,
        contractPage e e.sections[i] (numberAt header "position")
          (min DevTransfer.pageBytes t.limit) = some page ∧
        Within (min DevTransfer.pageBytes t.limit) page.2.1 page.2.2 ∧
        Ready (setFrontier t i
          (max t.sections[i]!.frontier (numberAt header "position" + page.1))) ∧
        run = ({ st with transfer := some (setFrontier t i
          (max t.sections[i]!.frontier (numberAt header "position" + page.1))) }, page.2)) ∨
      ((∀ i, ¬ Asks t header i) ∧
        run = (st, DevRender.error "diagnostic-page" (.semantic .invalid), [])))

/-- B3: a ready transfer answers every page request (`Answer`); none is refused for its size. -/
theorem page_served {t : DevTransfer.Transfer} (ht : Ready t) (st : DevRuntime.State)
    (header : Value) :
    ∃ r, Fvapi.Store.DevRuntime.diagnosticPage st t header = .ok r ∧
      Answer t st header (r.state, r.header, r.attachments) := by
  obtain ⟨e, source, rfl, hnone, hchunk, hok, hcap, hserved⟩ := ht
  unfold Fvapi.Store.DevRuntime.diagnosticPage
  by_cases h1 : textAt header "transfer_id" = (lazyOf e source).id
  · cases h2 : (lazyOf e source).sections.findIdx?
        (fun sect => sect.name == textAt header "section") with
    | none =>
      refine ⟨Fvapi.Store.DevRuntime.invalid st "diagnostic-page", by simp [h1, h2] <;> rfl,
        e, source, rfl, hcap, Or.inr ⟨fun i asks => ?_, rfl⟩⟩
      have found := asks.2.1
      rw [h2] at found
      cases found
    | some i =>
      by_cases h3 : (lazyOf e source).sections[i]!.frontier < numberAt header "position"
      · refine ⟨Fvapi.Store.DevRuntime.invalid st "diagnostic-page",
          by simp [h1, h2, h3] <;> rfl, e, source, rfl, hcap, Or.inr ⟨fun j asks => ?_, rfl⟩⟩
        obtain ⟨-, found, reached⟩ := asks
        rw [h2] at found
        cases found
        exact absurd reached (Nat.not_le.mpr h3)
      · obtain ⟨hi, -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp h2
        have hi' : i < e.sections.size := by simpa [lazyOf] using hi
        obtain ⟨hfront, hpages⟩ := hserved i hi'
        have hheld := FvapiProof.Store.N26Lazy.lazyOf_frontier e source i hi'
        obtain ⟨page, hpage, hend, hwithin⟩ := page_exists hpages
          (p := numberAt header "position") (by rw [hheld] at h3; omega)
        have hrun := FvapiProof.Store.N26Lazy.lazyPage_lazyOf shape st e source hchunk.1
          hchunk.wire hok hcap i hi' (numberAt header "position")
        rw [hpage] at hrun
        have hset := FvapiProof.Store.N26Lazy.lazyOf_set e source i
          (max (lazyOf e source).sections[i]!.frontier (numberAt header "position" + page.1)) hi'
        have hsrc : (lazyOf e source).source = some source := rfl
        refine ⟨⟨{ st with transfer := some (setFrontier (lazyOf e source) i
          (max (lazyOf e source).sections[i]!.frontier (numberAt header "position" + page.1))) },
          .value page.2.1 page.2.2⟩, ?_, e, source, rfl, hcap,
          Or.inl ⟨i, ⟨h1, h2, Nat.le_of_not_lt h3⟩, hi', page, hpage, hwithin, ?_, rfl⟩⟩
        · simp only [h1, h2, h3, hsrc, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [hrun, hset, hheld]
        · rw [hset, hheld]
          exact ⟨setFrontier e i _, source, rfl, hnone, hchunk, hok,
            FvapiProof.Store.N26Lazy.allCaptured_set source e i _ hcap,
            served_set hserved i _ fun _ => Nat.max_le.mpr ⟨hfront, hend⟩⟩
  · exact ⟨Fvapi.Store.DevRuntime.invalid st "diagnostic-page", by simp [h1] <;> rfl,
      e, source, rfl, hcap, Or.inr ⟨fun i asks => h1 asks.1, rfl⟩⟩

end

#print axioms start_ok
#print axioms start_refused
#print axioms start_ready
#print axioms page_served

end FvapiProof.Store.N26Start
