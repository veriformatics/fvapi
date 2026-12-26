import FvapiProof.Store.N26Emit

/-! SW-N26s c4 (contract v2.4 K3): a batched plan = the wide row plan — no plan for both, or the
same outcome (`batchOut` = `pageOut`): count k, header size H + attachment count m (the V01 lines),
data bytes D, drained bytes + denoted reply.
- The cache case (w ≤ max 1 b): `sourceBatchPlan_cache`, no E-A58 / E-A28 / PartOK premise — the
  case condition `hb` + `hlen` alone (the window read holds at most w rows: the carried count walks
  every row of its batch, `scanR` at most w); at b = `DevTransfer.pageItems` the case condition is
  automatic (`sourceBatchPlan_pageItems`); smaller forced sizes need the windowed theorem.
- Every b (b = 0 reads one row per batch): `sourceBatchPlan_windowed` under E-A58 premise S (a
  `files` item's streamed digest), E-A28 (a row's width = its item's printed size) + `Windowed`
  (the section's rows read at any start + length, viewed = a slice of one list); a held lazy
  transfer meets `Windowed` for every section (`held_windowed`: each window = a slice of the frozen
  capture, N26Assembly) ⇒ `sourceBatchPlan_held`.
- The writer: with `N26Emit.pageBytes_eq` (E-A58 S + E-A28 + selected PartOK + row uniformity, both
  supplied on a held route by `N26Emit.sourceRowsPlan_ok`) the batched bytes = the frozen writer's
  (`sourceBatchPlan_bytes`: the cache case; `sourceBatchPlan_held_bytes`: every b, held route).
`batchBytes` = a pure transcription of `ObservePage.write`'s batch arm: its IO binding rests on
tests, never on these theorems. -/

namespace FvapiProof.Store.N26Batch

open Fvapi.Json Fvapi.Store Fvapi.Store.ObserveEmit FvapiProof.Store.N26Emit
open FvapiProof.Bytes (listOf)

/-- The bytes `ObservePage.write` writes for a batched plan (its frame drained); `none` = it throws
before writing (a header over 16 MiB). -/
def batchBytes (bp : BatchPlan) : Option (List UInt8) :=
  if 16777216 < bp.hdr then none else some (drainP (ObservePage.batchFrame bp))

theorem hasPart_eq (r : ObserveRows.Row) : hasPart r = r.part?.isSome := by
  cases r <;> rfl

/-! ## One carried row = one `scanR` step + its sums -/

theorem step_spec (id name : String) (total position limit : Nat) (attached : Bool)
    (c : ObservePage.Carry) (r : ObserveRows.Row) :
    ∃ m d h bb, ObservePage.addPart position c.k c.metas c.data r.part? = (m, d) ∧
      ObservePage.costAt id name total position attached c.k (c.items + r.width) m d = (h, bb) ∧
      ((h ≤ limit ∧ h + bb ≤ limit ∧
          ObservePage.Carry.step id name total position limit attached c r =
            ⟨c.k + 1, c.items + r.width, m, d, if r.part?.isSome then c.parts + 1 else c.parts,
              some c.k, h, bb, if r.part?.isSome then c.parts + 1 else c.parts⟩) ∨
        (¬(h ≤ limit ∧ h + bb ≤ limit) ∧
          ObservePage.Carry.step id name total position limit attached c r =
            ⟨c.k + 1, c.items + r.width, m, d, if r.part?.isSome then c.parts + 1 else c.parts,
              c.best, c.hdr, c.dat, c.atts⟩)) := by
  rcases hmd : ObservePage.addPart position c.k c.metas c.data r.part? with ⟨m, d⟩
  rcases hcb : ObservePage.costAt id name total position attached c.k (c.items + r.width) m d
    with ⟨h, bb⟩
  refine ⟨m, d, h, bb, rfl, hcb, ?_⟩
  by_cases hfit : h ≤ limit ∧ h + bb ≤ limit
  · refine Or.inl ⟨hfit.1, hfit.2, ?_⟩
    simp only [ObservePage.Carry.step, hmd, hcb, hfit, and_self, ↓reduceIte]
  · refine Or.inr ⟨hfit, ?_⟩
    simp only [ObservePage.Carry.step, hmd, hcb, hfit, ↓reduceIte]

/-- The fold's count = `scanR`'s over the same rows from the carried sums. -/
theorem fold_best (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (rs : List ObserveRows.Row) (c : ObservePage.Carry),
    (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).best =
      ObservePage.scanR id name total position limit attached rs.length c.k c.items c.metas
        c.data c.best rs
  | [], _ => rfl
  | r :: rs, c => by
    rw [List.foldl_cons, fold_best id name total position limit attached rs, List.length_cons]
    obtain ⟨m, d, h, bb, hmd, hcb, hcase⟩ := step_spec id name total position limit attached c r
    simp only [ObservePage.scanR, hmd, hcb]
    rcases hcase with ⟨h1, h2, hF⟩ | ⟨hn, hF⟩
    · rw [hF]
      simp only [h1, h2, and_self, ↓reduceIte]
    · rw [hF]
      simp only [hn, ↓reduceIte]

/-- `scanR`'s fuel past its rows is unused. -/
theorem scanR_len (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (rs : List ObserveRows.Row) (n k items metas data : Nat) (best : Option Nat),
    rs.length ≤ n →
    ObservePage.scanR id name total position limit attached n k items metas data best rs =
      ObservePage.scanR id name total position limit attached rs.length k items metas data best rs
  | [], 0, _, _, _, _, _, _ => rfl
  | [], _ + 1, _, _, _, _, _, _ => rfl
  | _ :: _, 0, _, _, _, _, _, h => absurd h (by simp)
  | r :: rs, n + 1, k, items, metas, data, best, h => by
    have ih : ∀ k items metas data best, ObservePage.scanR id name total position limit attached
        n k items metas data best rs = ObservePage.scanR id name total position limit attached
        rs.length k items metas data best rs := fun k items metas data best =>
      scanR_len id name total position limit attached rs n k items metas data best
        (by simp only [List.length_cons] at h; omega)
    simp only [List.length_cons, ObservePage.scanR, ih]

theorem fold_k (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (rs : List ObserveRows.Row) (c : ObservePage.Carry),
    (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).k =
      c.k + rs.length
  | [], _ => rfl
  | r :: rs, c => by
    rw [List.foldl_cons, fold_k id name total position limit attached rs, List.length_cons]
    obtain ⟨m, d, h, bb, -, -, hcase⟩ := step_spec id name total position limit attached c r
    rcases hcase with ⟨-, -, hF⟩ | ⟨-, hF⟩ <;> (rw [hF]; dsimp only; omega)

theorem fold_items (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (rs : List ObserveRows.Row) (c : ObservePage.Carry),
    (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).items =
      c.items + (rs.map ObserveRows.Row.width).sum
  | [], _ => rfl
  | r :: rs, c => by
    rw [List.foldl_cons, fold_items id name total position limit attached rs, List.map_cons,
      List.sum_cons]
    obtain ⟨m, d, h, bb, -, -, hcase⟩ := step_spec id name total position limit attached c r
    rcases hcase with ⟨-, -, hF⟩ | ⟨-, hF⟩ <;> (rw [hF]; dsimp only; omega)

theorem fold_parts (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (rs : List ObserveRows.Row) (c : ObservePage.Carry) (ord : Nat),
    (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).parts =
      c.parts + (partSums rs.length ord rs).1
  | [], _, _ => rfl
  | r :: rs, c, ord => by
    obtain ⟨m, d, h, bb, -, -, hcase⟩ := step_spec id name total position limit attached c r
    have hp' : (ObservePage.Carry.step id name total position limit attached c r).parts =
        if r.part?.isSome then c.parts + 1 else c.parts := by
      rcases hcase with ⟨-, -, hF⟩ | ⟨-, hF⟩ <;> rw [hF]
    rw [List.foldl_cons, List.length_cons]
    cases hp : r.part? with
    | none =>
      rw [fold_parts id name total position limit attached rs _ ord, hp']
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, partSums]
    | some part =>
      rw [fold_parts id name total position limit attached rs _ (ord + 1), hp']
      simp only [hp, Option.isSome_some, ↓reduceIte, partSums]
      omega

/-- Every row with a part: the carried `blobs` widths = `partSums`'s, ids from the row count. -/
theorem fold_metas (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (rs : List ObserveRows.Row) (c : ObservePage.Carry), (∀ r ∈ rs, r.part?.isSome) →
    (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).metas =
      c.metas + (partSums rs.length (position + c.k) rs).2
  | [], _, _ => rfl
  | r :: rs, c, hall => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hall r (by simp))
    obtain ⟨m, d, h, bb, hmd, -, hcase⟩ := step_spec id name total position limit attached c r
    have hm : (ObservePage.Carry.step id name total position limit attached c r).metas = m ∧
        (ObservePage.Carry.step id name total position limit attached c r).k = c.k + 1 := by
      rcases hcase with ⟨-, -, hF⟩ | ⟨-, hF⟩ <;> (rw [hF]; exact ⟨rfl, rfl⟩)
    rw [List.foldl_cons, fold_metas id name total position limit attached rs _
      (fun r' hr => hall r' (List.mem_cons_of_mem _ hr)), hm.1, hm.2, List.length_cons]
    simp only [ObservePage.addPart, hp, Prod.mk.injEq] at hmd
    rw [← hmd.1]
    simp only [partSums, hp]
    rw [show metaWidth (sourcedOf (position + c.k) p) = ObservePage.metaBytes (position + c.k) p.2
      from rfl, show position + (c.k + 1) = position + c.k + 1 by omega]
    omega

theorem fold_data (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (rs : List ObserveRows.Row) (c : ObservePage.Carry),
    (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).data =
      c.data + ((rs.filterMap ObserveRows.Row.part?).map Prod.snd).sum
  | [], _ => rfl
  | r :: rs, c => by
    obtain ⟨m, d, h, bb, hmd, -, hcase⟩ := step_spec id name total position limit attached c r
    have hd : (ObservePage.Carry.step id name total position limit attached c r).data = d := by
      rcases hcase with ⟨-, -, hF⟩ | ⟨-, hF⟩ <;> rw [hF]
    rw [List.foldl_cons, fold_data id name total position limit attached rs, hd]
    cases hp : r.part? with
    | none =>
      simp only [ObservePage.addPart, hp, Prod.mk.injEq] at hmd
      simp only [List.filterMap_cons, hp, ← hmd.2]
    | some p =>
      simp only [ObservePage.addPart, hp, Prod.mk.injEq] at hmd
      simp only [List.filterMap_cons, hp, List.map_cons, List.sum_cons, ← hmd.2]
      omega

/-- The fold's last fit: the carried header, attachment count + data bytes = those of the step
that fit, its sums over the rows up to it. -/
theorem fold_last (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (rs : List ObserveRows.Row) (c : ObservePage.Carry) (kk : Nat),
    (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).best = some kk →
    (c.best = some kk ∧
      (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).hdr = c.hdr ∧
      (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).atts = c.atts ∧
      (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).dat = c.dat) ∨
    (∃ pre post, pre ≠ [] ∧ rs = pre ++ post ∧ c.k + pre.length = kk + 1 ∧
      (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).hdr =
        (ObservePage.costAt id name total position attached kk
          (pre.foldl (ObservePage.Carry.step id name total position limit attached) c).items
          (pre.foldl (ObservePage.Carry.step id name total position limit attached) c).metas
          (pre.foldl (ObservePage.Carry.step id name total position limit attached) c).data).1 ∧
      (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).atts =
        (pre.foldl (ObservePage.Carry.step id name total position limit attached) c).parts ∧
      (rs.foldl (ObservePage.Carry.step id name total position limit attached) c).dat =
        (pre.foldl (ObservePage.Carry.step id name total position limit attached) c).data)
  | [], _, _, h => Or.inl ⟨h, rfl, rfl, rfl⟩
  | r :: rs, c, kk, h => by
    rw [List.foldl_cons] at h ⊢
    have hk1 : (ObservePage.Carry.step id name total position limit attached c r).k = c.k + 1 :=
      fold_k id name total position limit attached [r] c
    obtain ⟨m, d, hh, bb, -, hcb, hcase⟩ := step_spec id name total position limit attached c r
    have hbd : bb = d := by
      have h' := congrArg Prod.snd hcb
      simp only [ObservePage.costAt] at h'
      exact h'.symm
    rcases fold_last id name total position limit attached rs _ kk h with
      ⟨h1, h2, h3, h4⟩ | ⟨pre, post, hne, hrs, hk, h2, h3, h4⟩
    · rcases hcase with ⟨-, -, hF⟩ | ⟨-, hF⟩
      · have hb1 : (ObservePage.Carry.step id name total position limit attached c r).best =
            some c.k := by rw [hF]
        have hkk : c.k = kk := Option.some.inj (hb1.symm.trans h1)
        refine Or.inr ⟨[r], rs, by simp, rfl, by simp only [List.length_singleton]; omega, ?_, ?_,
          ?_⟩
        · rw [h2, List.foldl_cons, List.foldl_nil, hF]
          dsimp only
          rw [← hkk, hcb]
        · rw [h3, List.foldl_cons, List.foldl_nil, hF]
        · rw [h4, List.foldl_cons, List.foldl_nil, hF]
          exact hbd
      · have e : (ObservePage.Carry.step id name total position limit attached c r).best = c.best ∧
            (ObservePage.Carry.step id name total position limit attached c r).hdr = c.hdr ∧
            (ObservePage.Carry.step id name total position limit attached c r).atts = c.atts ∧
            (ObservePage.Carry.step id name total position limit attached c r).dat = c.dat := by
          rw [hF]
          exact ⟨rfl, rfl, rfl, rfl⟩
        exact Or.inl ⟨e.1.symm.trans h1, h2.trans e.2.1, h3.trans e.2.2.1, h4.trans e.2.2.2⟩
    · refine Or.inr ⟨r :: pre, post, by simp, by rw [hrs, List.cons_append], ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons]
        omega
      · rw [h2, List.foldl_cons]
      · rw [h3, List.foldl_cons]
      · rw [h4, List.foldl_cons]

theorem partSums_append : ∀ (pre post : List ObserveRows.Row) (ord : Nat),
    partSums pre.length ord (pre ++ post) = partSums pre.length ord pre
  | [], _, _ => rfl
  | r :: pre, post, ord => by
    simp only [List.length_cons, List.cons_append]
    cases hp : r.part? with
    | none => simp only [partSums, hp, partSums_append pre post ord]
    | some p => simp only [partSums, hp, partSums_append pre post (ord + 1)]

theorem rowSums_append : ∀ (pre post : List ObserveRows.Row),
    ObservePage.rowSums pre.length (pre ++ post) = ObservePage.rowSums pre.length pre
  | [], _ => rfl
  | r :: pre, post => by
    simp only [List.length_cons, List.cons_append, ObservePage.rowSums, rowSums_append pre post]

theorem partSums_all : ∀ (rs : List ObserveRows.Row) (ord : Nat), (∀ r ∈ rs, r.part?.isSome) →
    (partSums rs.length ord rs).1 = rs.length
  | [], _, _ => rfl
  | r :: rs, ord, h => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h r (by simp))
    simp only [List.length_cons, partSums, hp,
      partSums_all rs (ord + 1) fun r' hr => h r' (List.mem_cons_of_mem _ hr)]

theorem partSums_none (n ord : Nat) (rs : List ObserveRows.Row) (h : ∀ r ∈ rs, r.part? = none) :
    partSums n ord rs = (0, 0) := by
  rw [partSums_eq, partsOf_none n ord rs h]
  rfl

/-- The counted header base at count `k` = the printed size of the page's header members. -/
theorem headerBase_members (id name : String) (total position k : Nat) :
    ObservePage.headerBase id name total position k =
      printSize (.obj (ObservePage.pageMembersOf id name total position k)) := rfl

/-- The cache fold's last fit (rows uniform: all with a part or none): its count is at most the
rows', its carried header = the wide frame's counted size at that count, its attachment count =
the wide frame's, its data bytes = its rows' part lengths. -/
theorem fold_fit (id name : String) (total position limit : Nat) (rows : List ObserveRows.Row)
    (hu : (∀ r ∈ rows, r.part? = none) ∨ (∀ r ∈ rows, r.part?.isSome)) (kk : Nat)
    (hb : (rows.foldl (ObservePage.Carry.step id name total position limit (rows.any hasPart))
      ObservePage.Carry.init).best = some kk) :
    kk ≤ rows.length ∧
    (rows.foldl (ObservePage.Carry.step id name total position limit (rows.any hasPart))
      ObservePage.Carry.init).hdr =
        (ObservePage.pageFrame ⟨id, name, total, position, kk, rows⟩).1 ∧
    (rows.foldl (ObservePage.Carry.step id name total position limit (rows.any hasPart))
      ObservePage.Carry.init).atts = (partSums kk (position + 1) rows).1 ∧
    (rows.foldl (ObservePage.Carry.step id name total position limit (rows.any hasPart))
      ObservePage.Carry.init).dat =
        (((rows.take kk).filterMap ObserveRows.Row.part?).map Prod.snd).sum := by
  rcases fold_last id name total position limit (rows.any hasPart) rows ObservePage.Carry.init kk
    hb with ⟨h0, -, -, -⟩ | ⟨pre, post, hne, hrows, hk, hhdr, hatts, hdat⟩
  · cases h0
  · have hk' : pre.length = kk := by
      have : ObservePage.Carry.init.k = 1 := rfl
      omega
    subst hk' hrows
    have e1 : (pre.foldl (ObservePage.Carry.step id name total position limit
        ((pre ++ post).any hasPart)) ObservePage.Carry.init).items =
        (pre.map ObserveRows.Row.width).sum := by
      rw [fold_items]
      simp only [ObservePage.Carry.init, Nat.zero_add]
    have e2 : ObservePage.rowSums pre.length (pre ++ post) =
        (pre.length, (pre.map ObserveRows.Row.width).sum) := by
      rw [rowSums_append, rowSums_eq, List.take_of_length_le (Nat.le_refl _)]
    have e3 := partSums_append pre post (position + 1)
    have e4 : (pre.foldl (ObservePage.Carry.step id name total position limit
        ((pre ++ post).any hasPart)) ObservePage.Carry.init).parts =
        (partSums pre.length (position + 1) pre).1 := by
      rw [fold_parts _ _ _ _ _ _ _ _ (position + 1)]
      simp only [ObservePage.Carry.init, Nat.zero_add]
    have e5 : (pre ++ post).take pre.length = pre := by simp
    refine ⟨by rw [List.length_append]; omega, ?_, by rw [hatts, e4, e3],
      by rw [hdat, fold_data, e5]; simp only [ObservePage.Carry.init, Nat.zero_add]⟩
    rw [hhdr]
    have hcost : ∀ (att : Bool) (I M D : Nat),
        (ObservePage.costAt id name total position att pre.length I M D).1 =
          ObservePage.headerBase id name total position pre.length + I + (pre.length - 1) +
            (if att then M + (pre.length - 1) else 0) := fun _ _ _ _ => rfl
    have hframe : (ObservePage.pageFrame ⟨id, name, total, position, pre.length, pre ++ post⟩).1 =
        printSize (.obj (ObservePage.pageMembersOf id name total position pre.length)) +
          (ObservePage.rowSums pre.length (pre ++ post)).2 +
          ((ObservePage.rowSums pre.length (pre ++ post)).1 - 1) +
          (partSums pre.length (position + 1) (pre ++ post)).2 +
          ((partSums pre.length (position + 1) (pre ++ post)).1 - 1) := rfl
    rw [hcost, hframe, e1, e2, e3, headerBase_members]
    rcases hu with hn | hs
    · have ha : (pre ++ post).any hasPart = false :=
        List.any_eq_false.mpr fun r hr => by rw [hasPart_eq, hn r hr]; simp
      have hz : partSums pre.length (position + 1) pre = (0, 0) :=
        partSums_none _ _ _ fun r hr => hn r (List.mem_append_left _ hr)
      simp only [ha, hz, Bool.false_eq_true, ↓reduceIte]
    · have ha : (pre ++ post).any hasPart = true := by
        obtain ⟨r, pre', rfl⟩ := List.exists_cons_of_ne_nil hne
        have hr := hs r (by simp)
        simp only [List.cons_append, List.any_cons, hasPart_eq, hr, Bool.true_or]
      have hM : (pre.foldl (ObservePage.Carry.step id name total position limit
          ((pre ++ post).any hasPart)) ObservePage.Carry.init).metas =
          (partSums pre.length (position + 1) pre).2 := by
        rw [fold_metas _ _ _ _ _ _ _ _ fun r hr => hs r (List.mem_append_left _ hr)]
        simp only [ObservePage.Carry.init, Nat.zero_add]
      have hL := partSums_all pre (position + 1) fun r hr => hs r (List.mem_append_left _ hr)
      rw [hM]
      simp only [ha, ↓reduceIte, hL]
      omega

/-! ## A batched plan's frame = the wide plan's -/

/-- An attachment list's bytes: each attachment's line, then its bytes. -/
def attsRest (l : List Sourced) : List UInt8 :=
  l.flatMap fun a => (line a).data.toList ++ (listOf a.bytes).take a.length

/-- A batched frame's bytes, any cache: the length line, the header object, the count line,
then the planned parts' attachments (none at a carried attachment count of 0). -/
theorem batchFrame_rest (bp : BatchPlan) :
    restAll (ObservePage.batchFrame bp) =
      (s!"{bp.hdr}\n").toUTF8.data.toList ++
        (restP (.objB .header
            (ObservePage.pageMembersOf bp.id bp.name bp.total bp.position bp.count) bp) ++
          ((s!"{bp.atts}\n").toUTF8.data.toList ++
            (if bp.atts = 0 then [] else attsRest (planParts bp)))) := by
  unfold ObservePage.batchFrame
  by_cases h0 : bp.atts = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, restAll, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rfl
  · cases hc : bp.cache with
    | some rows =>
      simp only [beq_iff_eq, h0, ↓reduceIte, hc, restAll, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, attsRest, planParts]
      rfl
    | none =>
      simp only [beq_iff_eq, h0, ↓reduceIte, hc, restAll, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, attsRest, planParts]
      rfl

/-- A batched plan with the wide plan's fields, items + parts as planned (from its cache or read
in batches), counted header size + attachment count owes the wide frame's bytes. -/
theorem frame_eq_gen (bp : BatchPlan) (pp : PagePlan) (hid : bp.id = pp.id)
    (hname : bp.name = pp.name) (htotal : bp.total = pp.total) (hpos : bp.position = pp.position)
    (hcount : bp.count = pp.count)
    (hitems : (planRows bp).map emit = (pp.rows.take pp.count).map emit)
    (hparts : planParts bp = partsOf pp.count (pp.position + 1) pp.rows)
    (hhdr : bp.hdr = (ObservePage.pageFrame pp).1)
    (hatts : bp.atts = (partSums pp.count (pp.position + 1) pp.rows).1) :
    restAll (ObservePage.batchFrame bp) = restAll (ObservePage.pageFrame pp).2 := by
  have hitemsV : itemsVB bp = itemsV pp := by
    unfold itemsVB itemsV
    rw [hitems]
  have hp : substPB bp = substP pp := by
    funext m
    simp only [substPB, substP, hitemsV]
  have hres : resultVB bp = resultV pp := by
    funext v
    cases v <;> simp only [resultVB, resultV, hp]
  have hnil : bp.atts = 0 → partsOf pp.count (pp.position + 1) pp.rows = [] := fun h0 => by
    rw [hatts, partSums_eq] at h0
    exact List.eq_nil_of_length_eq_zero h0
  have hblobs : blobsVB bp = blobsV pp := by
    unfold blobsVB blobsV
    by_cases h0 : bp.atts = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, hnil h0, List.map_nil]
    · simp only [beq_iff_eq, h0, ↓reduceIte, hparts]
  have hsub : substB .header bp = subst .header pp := by
    funext m
    simp only [substB, subst, substVB, substV, hres, hblobs]
  have hms : ObservePage.pageMembersOf bp.id bp.name bp.total bp.position bp.count =
      ObservePage.pageMembers pp := by
    rw [hid, hname, htotal, hpos, hcount]
    rfl
  have hR : (ObservePage.pageFrame pp).2 = [.raw (s!"{bp.hdr}\n").toUTF8,
      .obj .header (ObservePage.pageMembers pp) pp, .raw (s!"{bp.atts}\n").toUTF8,
      .atts pp.count (pp.position + 1) pp.rows] := by
    rw [hhdr, hatts]
    rfl
  have hobj : restP (.objB .header (ObservePage.pageMembers pp) bp) =
      restP (.obj .header (ObservePage.pageMembers pp) pp) := by
    simp only [restP, hsub]
  rw [batchFrame_rest, hR, hms, hobj]
  by_cases h0 : bp.atts = 0
  · simp only [h0, ↓reduceIte, restAll, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [restP, hnil h0, List.flatMap_nil, List.append_nil]
  · simp only [h0, ↓reduceIte, restAll, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hparts, attsRest]
    rfl

/-- Its written bytes = the wide plan's. -/
theorem bytes_eq_gen (bp : BatchPlan) (pp : PagePlan) (hid : bp.id = pp.id)
    (hname : bp.name = pp.name) (htotal : bp.total = pp.total) (hpos : bp.position = pp.position)
    (hcount : bp.count = pp.count)
    (hitems : (planRows bp).map emit = (pp.rows.take pp.count).map emit)
    (hparts : planParts bp = partsOf pp.count (pp.position + 1) pp.rows)
    (hhdr : bp.hdr = (ObservePage.pageFrame pp).1)
    (hatts : bp.atts = (partSums pp.count (pp.position + 1) pp.rows).1) :
    batchBytes bp = pageBytes pp := by
  unfold batchBytes pageBytes
  rw [hhdr, drainP_eq, drainP_eq,
    frame_eq_gen bp pp hid hname htotal hpos hcount hitems hparts hhdr hatts]

/-- The cache case: a batched plan holding the wide plan's rows (its cache), fields, counted header
size + attachment count owes the wide frame's bytes. -/
theorem frame_eq (bp : BatchPlan) (pp : PagePlan) (hid : bp.id = pp.id)
    (hname : bp.name = pp.name) (htotal : bp.total = pp.total) (hpos : bp.position = pp.position)
    (hcount : bp.count = pp.count) (hcache : bp.cache = some pp.rows)
    (hhdr : bp.hdr = (ObservePage.pageFrame pp).1)
    (hatts : bp.atts = (partSums pp.count (pp.position + 1) pp.rows).1) :
    restAll (ObservePage.batchFrame bp) = restAll (ObservePage.pageFrame pp).2 := by
  refine frame_eq_gen bp pp hid hname htotal hpos hcount ?_ ?_ hhdr hatts
  · unfold planRows
    rw [hcache, hcount]
  · unfold planParts
    rw [hcache, hcount, hpos]

/-- Its written bytes = the wide plan's. -/
theorem bytes_eq (bp : BatchPlan) (pp : PagePlan) (hid : bp.id = pp.id)
    (hname : bp.name = pp.name) (htotal : bp.total = pp.total) (hpos : bp.position = pp.position)
    (hcount : bp.count = pp.count) (hcache : bp.cache = some pp.rows)
    (hhdr : bp.hdr = (ObservePage.pageFrame pp).1)
    (hatts : bp.atts = (partSums pp.count (pp.position + 1) pp.rows).1) :
    batchBytes bp = pageBytes pp := by
  unfold batchBytes pageBytes
  rw [hhdr, drainP_eq, drainP_eq, frame_eq bp pp hid hname htotal hpos hcount hcache hhdr hatts]

/-- Its denoted reply = the wide plan's. -/
theorem denote_eq (bp : BatchPlan) (pp : PagePlan) (hid : bp.id = pp.id)
    (hname : bp.name = pp.name) (htotal : bp.total = pp.total) (hpos : bp.position = pp.position)
    (hcount : bp.count = pp.count) (hcache : bp.cache = some pp.rows) :
    (ObservePage.FramePlan.batch bp).denote = (ObservePage.FramePlan.page pp).denote := by
  simp only [ObservePage.FramePlan.denote, hcache, hid, hname, htotal, hpos, hcount]

/-- Without a cache: the denoted reply re-reads `count` rows from the position; = the wide plan's
when those rows' items + parts are the wide rows' first `count`. -/
theorem denote_eq_src (bp : BatchPlan) (pp : PagePlan) (hid : bp.id = pp.id)
    (hname : bp.name = pp.name) (htotal : bp.total = pp.total) (hpos : bp.position = pp.position)
    (hcount : bp.count = pp.count) (hcache : bp.cache = none)
    (hb : ((readRows bp.position bp.count bp.src).take bp.count).map ObserveRows.Row.build =
      (pp.rows.take pp.count).map ObserveRows.Row.build)
    (ha : ((readRows bp.position bp.count bp.src).filterMap ObserveRows.Row.part?).take bp.count =
      (pp.rows.filterMap ObserveRows.Row.part?).take pp.count) :
    (ObservePage.FramePlan.batch bp).denote = (ObservePage.FramePlan.page pp).denote := by
  simp only [ObservePage.FramePlan.denote, hcache]
  unfold ObservePage.pageAtts
  rw [hb, ha, hid, hname, htotal, hpos, hcount]

/-! ## The cache case: the batched plan = the wide row plan -/

/-- A page plan's data bytes: its first `count` rows' part lengths (the wire comparator's data
term). -/
def pageData (pp : PagePlan) : Nat :=
  (((pp.rows.take pp.count).filterMap ObserveRows.Row.part?).map Prod.snd).sum

/-- What a batched plan settles: its count, carried header size + attachment count (the V01 lines),
data bytes, drained bytes + denoted reply. -/
def batchOut (bp : BatchPlan) :
    Nat × Nat × Nat × Nat × Option (List UInt8) × (Value × List DevProtocol.Attachment) :=
  (bp.count, bp.hdr, bp.atts, bp.dat, batchBytes bp, (ObservePage.FramePlan.batch bp).denote)

/-- The same of the wide plan: its count, counted header size H + attachment count, the selected
parts' declared lengths, drained bytes + denoted reply. Under S + E-A28 + selected PartOK,
`N26Emit.pageFrame_size` identifies H with the printed size of the expanded planned header; a
section plan's uniform rows also identify that header with its denoted reply's completed header
(`N26Emit.pageBytes_eq`). -/
def pageOut (pp : PagePlan) :
    Nat × Nat × Nat × Nat × Option (List UInt8) × (Value × List DevProtocol.Attachment) :=
  (pp.count, (ObservePage.pageFrame pp).1, (partSums pp.count (pp.position + 1) pp.rows).1,
    pageData pp, pageBytes pp, (ObservePage.FramePlan.page pp).denote)

theorem out_eq {bp : BatchPlan} {pp : PagePlan} (hc : bp.count = pp.count)
    (hh : bp.hdr = (ObservePage.pageFrame pp).1)
    (ha : bp.atts = (partSums pp.count (pp.position + 1) pp.rows).1) (hd : bp.dat = pageData pp)
    (hb : batchBytes bp = pageBytes pp)
    (hden : (ObservePage.FramePlan.batch bp).denote = (ObservePage.FramePlan.page pp).denote) :
    batchOut bp = pageOut pp := by
  unfold batchOut pageOut
  rw [hc, hh, ha, hd, hb, hden]

/-- SW-N26s c4 (contract v2.4 K3), b ≥ w: the batched plan of a section page = the wide row plan
— no plan for both, or the same outcome. `hlen`: the window read holds at most w rows (on the held
route `Windowed` implies it). -/
theorem sourceBatchPlan_cache (source : DevTransfer.ObsSource) (id name : String)
    (chunk total position limit b : Nat)
    (hb : min (total - position) DevTransfer.pageItems ≤ max 1 b)
    (hlen : (ObserveRows.sectionRows source.machine source.acks source.accepted chunk
      ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name position
      (min (total - position) DevTransfer.pageItems)).length ≤
        min (total - position) DevTransfer.pageItems) :
    (ObservePage.sourceBatchPlan source id name chunk total position limit b).map
        batchOut =
      (ObservePage.sourceRowsPlan source id name chunk total position limit).map
        pageOut := by
  have hpi : DevTransfer.pageItems = 1024 := rfl
  have hu := N26Rows.sectionRows_uniform source.machine source.acks source.accepted chunk
    ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name position
    (min (total - position) DevTransfer.pageItems)
  unfold ObservePage.sourceBatchPlan ObservePage.sourceRowsPlan ObservePage.pageCountR
  by_cases hw : min (total - position) DevTransfer.pageItems = 0
  · have htp : total ≤ position := by omega
    rw [hw] at hlen
    have hnil := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    simp only [hw, htp, ↓reduceIte, hnil, Option.map_some, Option.some.injEq]
    exact out_eq rfl rfl rfl rfl
      (bytes_eq _ ⟨id, name, total, position, 0, []⟩ rfl rfl rfl rfl rfl rfl rfl rfl)
      (denote_eq _ ⟨id, name, total, position, 0, []⟩ rfl rfl rfl rfl rfl rfl)
  · have htp : ¬ total ≤ position := by omega
    have hm : min (max 1 b) (min (total - position) DevTransfer.pageItems) =
        min (total - position) DevTransfer.pageItems := Nat.min_eq_right hb
    simp only [hw, htp, ↓reduceIte, ObserveEmit.BatchSrc.size, hm, ObserveEmit.readRows,
      Nat.le_refl]
    generalize ObserveRows.sectionRows source.machine source.acks source.accepted chunk
      ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name position
      (min (total - position) DevTransfer.pageItems) = rows at hlen hu ⊢
    have ha : rows.any hasPart = rows.any (·.part?.isSome) := by
      rw [show hasPart = (fun r : ObserveRows.Row => r.part?.isSome) from funext hasPart_eq]
    have key : (rows.foldl (ObservePage.Carry.step id name total position limit
        (rows.any hasPart)) ObservePage.Carry.init).best =
        ObservePage.scanR id name total position limit (rows.any (·.part?.isSome))
          (min (total - position) DevTransfer.pageItems) 1 0 0 0 none rows := by
      rw [fold_best, scanR_len id name total position limit _ rows _ 1 0 0 0 none hlen, ha]
      rfl
    rw [← key]
    cases hbest : (rows.foldl (ObservePage.Carry.step id name total position limit
        (rows.any hasPart)) ObservePage.Carry.init).best with
    | none => rfl
    | some kk =>
      obtain ⟨-, hhdr, hatts, hdat⟩ := fold_fit id name total position limit rows hu kk hbest
      simp only [Option.map_some, Option.some.injEq]
      exact out_eq rfl hhdr hatts hdat
        (bytes_eq _ ⟨id, name, total, position, kk, rows⟩ rfl rfl rfl rfl rfl rfl hhdr hatts)
        (denote_eq _ ⟨id, name, total, position, kk, rows⟩ rfl rfl rfl rfl rfl rfl)

/-- The full-window specialization (b = `DevTransfer.pageItems` ≥ w): the cache case, `hlen`
alone. -/
theorem sourceBatchPlan_pageItems (source : DevTransfer.ObsSource) (id name : String)
    (chunk total position limit : Nat)
    (hlen : (ObserveRows.sectionRows source.machine source.acks source.accepted chunk
      ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name position
      (min (total - position) DevTransfer.pageItems)).length ≤
        min (total - position) DevTransfer.pageItems) :
    (ObservePage.sourceBatchPlan source id name chunk total position limit
        DevTransfer.pageItems).map
        batchOut =
      (ObservePage.sourceRowsPlan source id name chunk total position limit).map
        pageOut :=
  sourceBatchPlan_cache source id name chunk total position limit DevTransfer.pageItems
    (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_max_right _ _)) hlen

/-- SW-N26s c4, the writer: a cached batched plan's drained bytes = the frozen `writeFrame`'s for
the page it denotes, under E-A58 premise S + E-A28 + the wide plan's parts' PartOK
(`N26Emit.sourceRowsPlan_ok` supplies it on the held-source route). -/
theorem sourceBatchPlan_bytes (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (source : DevTransfer.ObsSource) (id name : String) (chunk total position limit b : Nat)
    (hb : min (total - position) DevTransfer.pageItems ≤ max 1 b)
    (hlen : (ObserveRows.sectionRows source.machine source.acks source.accepted chunk
      ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name position
      (min (total - position) DevTransfer.pageItems)).length ≤
        min (total - position) DevTransfer.pageItems)
    (hok : ∀ pp, ObservePage.sourceRowsPlan source id name chunk total position limit = some pp →
      ∀ a ∈ partsOf pp.count (pp.position + 1) pp.rows, PartOK a)
    {bp : BatchPlan}
    (hbp : ObservePage.sourceBatchPlan source id name chunk total position limit b = some bp) :
    batchBytes bp = frameBytes (ObservePage.FramePlan.batch bp).denote.1
      (ObservePage.FramePlan.batch bp).denote.2 := by
  have h := sourceBatchPlan_cache source id name chunk total position limit b hb hlen
  rw [hbp] at h
  cases hrp : ObservePage.sourceRowsPlan source id name chunk total position limit with
  | none =>
    rw [hrp] at h
    simp at h
  | some pp =>
    rw [hrp] at h
    simp only [Option.map_some, Option.some.injEq, batchOut, pageOut, Prod.mk.injEq] at h
    obtain ⟨-, -, -, -, hbytes, hden⟩ := h
    have hu : (∀ r ∈ pp.rows, r.part? = none) ∨ (∀ r ∈ pp.rows, r.part?.isSome) := by
      have hrp' := hrp
      simp only [ObservePage.sourceRowsPlan, Option.map_eq_some_iff] at hrp'
      obtain ⟨count, -, rfl⟩ := hrp'
      exact N26Rows.sectionRows_uniform _ _ _ _ _ _ _ _
    rw [hbytes, hden, pageBytes_eq S shape pp hu (hok pp hrp)]

/-! ## Every batch size -/

/-- Section `name`'s rows of a frozen source at chunk size `chunk`, read at any start + length and
viewed (item, part), = a slice of one list `L` (`held_windowed`: every section of a held lazy
transfer). -/
def Windowed (source : DevTransfer.ObsSource) (chunk : Nat) (name : String)
    (L : List (Value × Option DevTransfer.Part)) : Prop :=
  ∀ p k, (ObserveRows.sectionRows source.machine source.acks source.accepted chunk
    ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name p k).map
      N26Rows.rowView = (L.drop p).take k

/-- One carried row depends on its view alone (E-A28: its width = its item's printed size). -/
theorem step_congr (shape : FvapiSpec.Store.Formats.Sha256Output32) (id name : String)
    (total position limit : Nat) (attached : Bool) (c : ObservePage.Carry)
    {r r' : ObserveRows.Row} (h : N26Rows.rowView r = N26Rows.rowView r') :
    ObservePage.Carry.step id name total position limit attached c r =
      ObservePage.Carry.step id name total position limit attached c r' := by
  have hb : r.build = r'.build := congrArg Prod.fst h
  have hp : r.part? = r'.part? := congrArg Prod.snd h
  have hw : r.width = r'.width := by
    rw [N26Rows.width_eq shape, N26Rows.width_eq shape, hb]
  simp only [ObservePage.Carry.step, hw, hp]

theorem fold_congr (shape : FvapiSpec.Store.Formats.Sha256Output32) (id name : String)
    (total position limit : Nat) (attached : Bool) :
    ∀ (rs rs' : List ObserveRows.Row) (c : ObservePage.Carry),
    rs.map N26Rows.rowView = rs'.map N26Rows.rowView →
    rs.foldl (ObservePage.Carry.step id name total position limit attached) c =
      rs'.foldl (ObservePage.Carry.step id name total position limit attached) c
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | r :: rs, r' :: rs', c, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.foldl_cons, List.foldl_cons,
      step_congr shape id name total position limit attached c h.1]
    exact fold_congr shape id name total position limit attached rs rs' _ h.2

/-- The count pass's remaining batches = one fold over the rows they read, each batch at most its
length. -/
theorem countRest_rows (id name : String) (total position limit : Nat) (attached : Bool)
    (src : BatchSrc) (hl : ∀ q m, (readRows q m src).length ≤ m) :
    ∀ (fuel q n : Nat) (c : ObservePage.Carry), n ≤ fuel →
    ObservePage.countRest id name total position limit attached src q n c =
      (srcRows src q n).foldl (ObservePage.Carry.step id name total position limit attached) c
  | 0, q, n, c, h => by
    have h0 : n = 0 := by omega
    subst h0
    rw [ObservePage.countRest.eq_1, srcRows_zero]
    rfl
  | fuel + 1, q, n, c, h => by
    by_cases h0 : n = 0
    · subst h0
      rw [ObservePage.countRest.eq_1, srcRows_zero]
      rfl
    · have h1 := src.size_pos h0
      rw [ObservePage.countRest.eq_1, srcRows_pos src q n h0, List.foldl_append,
        List.take_of_length_le (hl _ _)]
      simp only [h0, ↓reduceDIte]
      exact countRest_rows id name total position limit attached src hl fuel _ _ _ (by omega)

theorem tile {α : Type} (L : List α) (q m d : Nat) :
    (L.drop q).take m ++ (L.drop (q + m)).take d = (L.drop q).take (m + d) := by
  rw [List.take_add, List.drop_drop]

/-- A windowed source's batched reads tile its slice. -/
theorem srcRows_view (src : BatchSrc) (L : List (Value × Option DevTransfer.Part))
    (hw : ∀ p k, (readRows p k src).map N26Rows.rowView = (L.drop p).take k) :
    ∀ (fuel q n : Nat), n ≤ fuel → (srcRows src q n).map N26Rows.rowView = (L.drop q).take n
  | 0, q, n, h => by
    have h0 : n = 0 := by omega
    subst h0
    rw [srcRows_zero]
    rfl
  | fuel + 1, q, n, h => by
    by_cases h0 : n = 0
    · subst h0
      rw [srcRows_zero]
      rfl
    · have h1 := src.size_pos h0
      have h2 := src.size_le n
      have e : src.size n + (n - src.size n) = n := by omega
      rw [srcRows_pos src q n h0, List.map_append, List.map_take, hw,
        srcRows_view src L hw fuel _ _ (by omega), List.take_take, Nat.min_self, tile, e]

theorem srcRows_length (src : BatchSrc) :
    ∀ (fuel q n : Nat), n ≤ fuel → (srcRows src q n).length ≤ n
  | 0, q, n, h => by
    have h0 : n = 0 := by omega
    subst h0
    rw [srcRows_zero]
    simp
  | fuel + 1, q, n, h => by
    by_cases h0 : n = 0
    · subst h0
      rw [srcRows_zero]
      simp
    · have h1 := src.size_pos h0
      have h2 := src.size_le n
      rw [srcRows_pos src q n h0, List.length_append, List.length_take]
      have h3 := srcRows_length src fuel (q + src.size n) (n - src.size n) (by omega)
      have h4 := Nat.min_le_left (src.size n) (readRows q (src.size n) src).length
      omega

theorem partsOf_fuel : ∀ (rs : List ObserveRows.Row) (n ord : Nat), rs.length ≤ n →
    partsOf n ord rs = partsOf rs.length ord rs
  | [], 0, _, _ => rfl
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (by simp)
  | r :: rs, n + 1, ord, h => by
    simp only [List.length_cons] at h ⊢
    cases hp : r.part? with
    | some part => simp only [partsOf, hp, partsOf_fuel rs n (ord + 1) (by omega)]
    | none => simp only [partsOf, hp, partsOf_fuel rs n ord (by omega)]

theorem partsOf_append : ∀ (xs ys : List ObserveRows.Row) (ord : Nat),
    partsOf (xs ++ ys).length ord (xs ++ ys) =
      partsOf xs.length ord xs ++ partsOf ys.length (ord + (partsOf xs.length ord xs).length) ys
  | [], ys, ord => by simp [partsOf]
  | r :: xs, ys, ord => by
    simp only [List.cons_append, List.length_cons]
    cases hp : r.part? with
    | some part =>
      simp only [partsOf, hp, partsOf_append xs ys (ord + 1), List.cons_append, List.length_cons]
      rw [show ord + 1 + (partsOf xs.length (ord + 1) xs).length =
        ord + ((partsOf xs.length (ord + 1) xs).length + 1) by omega]
    | none => simp only [partsOf, hp, partsOf_append xs ys ord]

theorem partsIn_eq : ∀ (n ord : Nat) (rs : List ObserveRows.Row),
    partsIn n rs = (partsOf n ord rs).length
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | n + 1, ord, r :: rs => by
    cases hp : r.part? with
    | some part =>
      simp only [partsIn, partsOf, hp, hasPart_eq, Option.isSome_some, ↓reduceIte,
        List.length_cons, partsIn_eq n (ord + 1) rs]
      omega
    | none =>
      simp only [partsIn, partsOf, hp, hasPart_eq, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, partsIn_eq n ord rs]
      omega

theorem partsOf_take : ∀ (n ord : Nat) (rs : List ObserveRows.Row),
    partsOf n ord (rs.take n) = partsOf n ord rs
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | n + 1, ord, r :: rs => by
    cases hp : r.part? with
    | some part => simp only [List.take_succ_cons, partsOf, hp, partsOf_take n (ord + 1) rs]
    | none => simp only [List.take_succ_cons, partsOf, hp, partsOf_take n ord rs]

theorem partsOf_congr : ∀ (n ord : Nat) (rs rs' : List ObserveRows.Row),
    rs.map ObserveRows.Row.part? = rs'.map ObserveRows.Row.part? →
    partsOf n ord rs = partsOf n ord rs'
  | 0, _, _, _, _ => rfl
  | _ + 1, _, [], [], _ => rfl
  | _ + 1, _, [], _ :: _, h => by simp at h
  | _ + 1, _, _ :: _, [], h => by simp at h
  | n + 1, ord, r :: rs, r' :: rs', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases hp : r'.part? with
    | some part => simp only [partsOf, h1, hp, partsOf_congr n (ord + 1) rs rs' h2]
    | none => simp only [partsOf, h1, hp, partsOf_congr n ord rs rs' h2]

/-- The batched parts = the batched rows' parts, ids from `ord`. -/
theorem srcParts_eq (src : BatchSrc) : ∀ (fuel q n ord : Nat), n ≤ fuel →
    srcParts src q n ord = partsOf n ord (srcRows src q n)
  | 0, q, n, ord, h => by
    have h0 : n = 0 := by omega
    subst h0
    rw [srcParts_zero, srcRows_zero]
    rfl
  | fuel + 1, q, n, ord, h => by
    by_cases h0 : n = 0
    · subst h0
      rw [srcParts_zero, srcRows_zero]
      rfl
    · have h1 := src.size_pos h0
      have h2 := src.size_le n
      have hT := srcRows_length src fuel (q + src.size n) (n - src.size n) (by omega)
      rw [srcParts_pos src q n ord h0, srcRows_pos src q n h0,
        srcParts_eq src fuel _ _ _ (by omega)]
      generalize readRows q (src.size n) src = B
      generalize srcRows src (q + src.size n) (n - src.size n) = T at hT ⊢
      generalize src.size n = m at h1 h2 hT ⊢
      have hX : (B.take m).length ≤ m := by
        rw [List.length_take]
        exact Nat.min_le_left _ _
      rw [partsOf_fuel (B.take m ++ T) n ord (by rw [List.length_append]; omega), partsOf_append,
        ← partsOf_fuel (B.take m) m ord hX, partsOf_take, ← partsOf_fuel T (n - m) _ hT,
        ← partsIn_eq m ord B]

theorem filterMap_take_some : ∀ (rs : List ObserveRows.Row) (n : Nat),
    (∀ r ∈ rs, r.part?.isSome) →
    (rs.filterMap ObserveRows.Row.part?).take n = (rs.take n).filterMap ObserveRows.Row.part?
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | r :: rs, n + 1, h => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h r (by simp))
    simp only [List.filterMap_cons, hp, List.take_succ_cons]
    rw [filterMap_take_some rs n fun r' hr => h r' (List.mem_cons_of_mem _ hr)]

theorem filterMap_take (rs : List ObserveRows.Row) (n : Nat)
    (hu : (∀ r ∈ rs, r.part? = none) ∨ (∀ r ∈ rs, r.part?.isSome)) :
    (rs.filterMap ObserveRows.Row.part?).take n = (rs.take n).filterMap ObserveRows.Row.part? := by
  rcases hu with hn | hs
  · rw [List.filterMap_eq_nil_iff.mpr fun a ha => hn a ha,
      List.filterMap_eq_nil_iff.mpr fun a ha => hn a (List.mem_of_mem_take ha)]
    exact List.take_nil
  · exact filterMap_take_some rs n hs

theorem any_take (X : List (Value × Option DevTransfer.Part)) (m w : Nat) (h1 : 1 ≤ m)
    (hmw : m ≤ w) (hu : (∀ v ∈ X.take w, v.2 = none) ∨ (∀ v ∈ X.take w, v.2.isSome)) :
    (X.take m).any (fun v => v.2.isSome) = (X.take w).any (fun v => v.2.isSome) := by
  rcases hu with hn | hs
  · have hsub : ∀ v ∈ X.take m, v ∈ X.take w := fun v hv => by
      rw [← Nat.min_eq_left hmw, ← List.take_take] at hv
      exact List.mem_of_mem_take hv
    rw [List.any_eq_false.mpr fun v hv => by simp [hn v (hsub v hv)],
      List.any_eq_false.mpr fun v hv => by simp [hn v hv]]
  · cases X with
    | nil => simp
    | cons x X =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have hx := hs x (by simp)
      simp only [List.take_succ_cons, List.any_cons, hx, Bool.true_or]

theorem any_view (rs : List ObserveRows.Row) :
    rs.any hasPart = (rs.map N26Rows.rowView).any (fun v => v.2.isSome) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.any_cons, List.map_cons, ih, hasPart_eq]; rfl

theorem build_view (rs : List ObserveRows.Row) :
    rs.map ObserveRows.Row.build = (rs.map N26Rows.rowView).map Prod.fst := by
  rw [List.map_map]
  rfl

theorem part_view (rs : List ObserveRows.Row) :
    rs.map ObserveRows.Row.part? = (rs.map N26Rows.rowView).map Prod.snd := by
  rw [List.map_map]
  rfl

theorem filterMap_view (rs : List ObserveRows.Row) :
    rs.filterMap ObserveRows.Row.part? = (rs.map N26Rows.rowView).filterMap Prod.snd := by
  rw [List.filterMap_map]
  rfl

/-- SW-N26s c4 (contract v2.4 K3), every batch size (b = 0 reads one row per batch): under E-A58
premise S, E-A28 and a windowed section, the batched plan of a section page = the wide row plan —
no plan for both, or the same outcome. -/
theorem sourceBatchPlan_windowed (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (source : DevTransfer.ObsSource) (id name : String) (chunk total position limit b : Nat)
    (L : List (Value × Option DevTransfer.Part)) (hwin : Windowed source chunk name L) :
    (ObservePage.sourceBatchPlan source id name chunk total position limit b).map
        batchOut =
      (ObservePage.sourceRowsPlan source id name chunk total position limit).map
        pageOut := by
  have hlen0 : ∀ p k, (ObserveRows.sectionRows source.machine source.acks source.accepted chunk
      ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name p k).length ≤ k := by
    intro p k
    rw [← List.length_map (f := N26Rows.rowView), hwin p k, List.length_take]
    exact Nat.min_le_left _ _
  by_cases hbw : min (total - position) DevTransfer.pageItems ≤ max 1 b
  · exact sourceBatchPlan_cache source id name chunk total position limit b hbw (hlen0 _ _)
  have hw0 : min (total - position) DevTransfer.pageItems ≠ 0 := by omega
  have htp : ¬ total ≤ position := by
    intro h
    apply hw0
    rw [show total - position = 0 by omega]
    rfl
  have hm : min (max 1 b) (min (total - position) DevTransfer.pageItems) = max 1 b :=
    Nat.min_eq_left (by omega)
  have hR := hwin position (min (total - position) DevTransfer.pageItems)
  have hu := N26Rows.sectionRows_uniform source.machine source.acks source.accepted chunk
    ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name position
    (min (total - position) DevTransfer.pageItems)
  have hlenR := hlen0 position (min (total - position) DevTransfer.pageItems)
  unfold ObservePage.sourceBatchPlan ObservePage.sourceRowsPlan ObservePage.pageCountR
  simp only [hw0, htp, ↓reduceIte, ObserveEmit.BatchSrc.size, hm, hbw]
  have hsw : ∀ p k, (readRows p k ⟨source, ⟨source.live, source.stable, source.liveParts,
      source.stableParts⟩, chunk, name, b⟩).map N26Rows.rowView = (L.drop p).take k :=
    fun p k => hwin p k
  generalize (⟨source, ⟨source.live, source.stable, source.liveParts, source.stableParts⟩, chunk,
    name, b⟩ : BatchSrc) = src at hsw ⊢
  generalize ObserveRows.sectionRows source.machine source.acks source.accepted chunk
    ⟨source.live, source.stable, source.liveParts, source.stableParts⟩ name position
    (min (total - position) DevTransfer.pageItems) = R at hR hu hlenR ⊢
  generalize min (total - position) DevTransfer.pageItems = w at hR hu hlenR hbw hw0 ⊢
  have hl : ∀ q m, (readRows q m src).length ≤ m := fun q m => by
    rw [← List.length_map (f := N26Rows.rowView), hsw q m, List.length_take]
    exact Nat.min_le_left _ _
  have hb1 : 1 ≤ max 1 b := Nat.le_max_left _ _
  have hbw' : max 1 b ≤ w := by omega
  have hB := hsw position (max 1 b)
  have huv : (∀ v ∈ (L.drop position).take w, v.2 = none) ∨
      (∀ v ∈ (L.drop position).take w, v.2.isSome) := by
    rw [← hR]
    rcases hu with hn | hs
    · left
      intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      exact hn r hr
    · right
      intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      exact hs r hr
  have hatt : (readRows position (max 1 b) src).any hasPart = R.any hasPart := by
    rw [any_view, any_view, hB, hR]
    exact any_take _ _ _ hb1 hbw' huv
  have e : max 1 b + (w - max 1 b) = w := by omega
  have hcarry : ObservePage.countRest id name total position limit
      ((readRows position (max 1 b) src).any hasPart) src (position + max 1 b) (w - max 1 b)
      ((readRows position (max 1 b) src).foldl (ObservePage.Carry.step id name total position
        limit ((readRows position (max 1 b) src).any hasPart)) ObservePage.Carry.init) =
      R.foldl (ObservePage.Carry.step id name total position limit (R.any hasPart))
        ObservePage.Carry.init := by
    rw [hatt, countRest_rows id name total position limit _ src hl (w - max 1 b) _ _ _
      (Nat.le_refl _), ← List.foldl_append]
    apply fold_congr shape
    rw [List.map_append, hB, srcRows_view src L hsw _ _ _ (Nat.le_refl _), tile, e, hR]
  rw [hcarry]
  have ha : R.any hasPart = R.any (·.part?.isSome) := by
    rw [show hasPart = (fun r : ObserveRows.Row => r.part?.isSome) from funext hasPart_eq]
  have key : (R.foldl (ObservePage.Carry.step id name total position limit (R.any hasPart))
      ObservePage.Carry.init).best =
      ObservePage.scanR id name total position limit (R.any (·.part?.isSome)) w 1 0 0 0 none R := by
    rw [fold_best, scanR_len id name total position limit _ R _ 1 0 0 0 none hlenR, ha]
    rfl
  rw [← key]
  cases hbest : (R.foldl (ObservePage.Carry.step id name total position limit (R.any hasPart))
      ObservePage.Carry.init).best with
  | none => rfl
  | some kk =>
    obtain ⟨hkk, hhdr, hatts, hdat⟩ := fold_fit id name total position limit R hu kk hbest
    have hkw : kk ≤ w := Nat.le_trans hkk hlenR
    have hE : ∀ rs : List ObserveRows.Row, rs.map emit = rs.map ObserveRows.Row.build :=
      fun rs => List.map_congr_left fun r _ => emit_eq S r
    simp only [Option.map_some, Option.some.injEq]
    refine out_eq rfl hhdr hatts hdat ?_ ?_
    · apply bytes_eq_gen _ ⟨id, name, total, position, kk, R⟩ rfl rfl rfl rfl rfl ?_ ?_ hhdr hatts
      · show (srcRows src position kk).map emit = (R.take kk).map emit
        rw [hE, hE, build_view, build_view, srcRows_view src L hsw _ _ _ (Nat.le_refl _),
          List.map_take (f := N26Rows.rowView), hR, List.take_take, Nat.min_eq_left hkw]
      · show srcParts src position kk (position + 1) = partsOf kk (position + 1) R
        rw [srcParts_eq src kk _ _ _ (Nat.le_refl _), ← partsOf_take kk (position + 1) R]
        apply partsOf_congr
        rw [part_view, part_view, srcRows_view src L hsw _ _ _ (Nat.le_refl _),
          List.map_take (f := N26Rows.rowView), hR, List.take_take, Nat.min_eq_left hkw]
    · apply denote_eq_src _ ⟨id, name, total, position, kk, R⟩ rfl rfl rfl rfl rfl rfl
      · show ((readRows position kk src).take kk).map ObserveRows.Row.build =
          (R.take kk).map ObserveRows.Row.build
        rw [build_view, build_view, List.map_take (f := N26Rows.rowView),
          List.map_take (f := N26Rows.rowView), hsw, hR, List.take_take, List.take_take,
          Nat.min_self, Nat.min_eq_left hkw]
      · show ((readRows position kk src).filterMap ObserveRows.Row.part?).take kk =
          (R.filterMap ObserveRows.Row.part?).take kk
        rw [filterMap_take R kk hu,
          List.take_of_length_le (Nat.le_trans (List.length_filterMap_le _ _) (hl _ _)),
          filterMap_view, filterMap_view, hsw, List.map_take (f := N26Rows.rowView), hR,
          List.take_take, Nat.min_eq_left hkw]

/-! ## The held lazy transfer: every section is windowed -/

theorem zip_drop {α β : Type} : ∀ (p : Nat) (I : List α) (Q : List β),
    (I.zip Q).drop p = (I.drop p).zip (Q.drop p)
  | 0, _, _ => rfl
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | p + 1, _ :: I, _ :: Q => by
    simp only [List.zip_cons_cons, List.drop_succ_cons]
    exact zip_drop p I Q

theorem zip_take {α β : Type} : ∀ (k : Nat) (I : List α) (Q : List β),
    (I.zip Q).take k = (I.take k).zip (Q.take k)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | k + 1, _ :: I, _ :: Q => by
    simp only [List.zip_cons_cons, List.take_succ_cons]
    rw [zip_take k I Q]

open FvapiProof.Store.N26Lazy (AllCaptured SourceOK)

theorem sectionWindow_data (mt : ModelIO.Machine) (acks : Hist Acknowledgment)
    (accepted : List String) (size : Nat) (r : ObservePages.Regions) (p k : Nat) :
    ObservePages.sectionWindow (some mt) acks accepted size r "data" p k =
      (ObservePages.dataWindow mt.persistence.core size r.live r.stable r.liveParts r.stableParts
        p k).map Prod.fst := rfl

theorem dataParts_some_eq (mt : ModelIO.Machine) (size : Nat) (r : ObservePages.Regions)
    (p k : Nat) :
    ObservePages.dataParts (some mt) size r p k =
      (ObservePages.dataWindow mt.persistence.core size r.live r.stable r.liveParts r.stableParts
        p k).map Prod.snd := rfl

/-- A held lazy transfer's sections are windowed: each window = a slice of the frozen capture
(N26Assembly; `data`: its items zipped with its parts). -/
theorem held_windowed {e : DevTransfer.Transfer} {src : DevTransfer.ObsSource}
    (hok : SourceOK src e.chunkBytes) (hcap : AllCaptured src e) {i : Nat}
    (hi : i < e.sections.size) : ∃ L, Windowed src e.chunkBytes e.sections[i].name L := by
  obtain ⟨C, hC, hn, -, -⟩ := hcap i hi
  rw [← hn]
  cases hm : src.machine with
  | none =>
    have hC' : C ∈ ModelCapture.sections none src.acks src.accepted e.chunkBytes := by
      simpa [FvapiProof.Store.N26Lazy.captureOf, hm] using hC
    by_cases hd : C.name = "data"
    · refine ⟨[], fun p k => ?_⟩
      rw [N26Rows.sectionRows_view, N26Rows.sectionViews_shape, hm]
      simp [hd]
    · refine ⟨C.items.toList.map N26Rows.valView, fun p k => ?_⟩
      rw [N26Rows.sectionRows_view, N26Rows.sectionViews_shape, hm]
      simp only [hd, ↓reduceIte]
      rw [FvapiProof.Store.N26Assembly.sectionWindow_none src.acks src.accepted e.chunkBytes _ C hC'
        p k, List.map_take, List.map_drop]
  | some mt =>
    obtain ⟨inv, hreg⟩ := hok mt hm
    have hC' : C ∈ ModelCapture.sections (some (mt.map ModelTables.Tables.project)) src.acks
        src.accepted e.chunkBytes := by
      simpa [FvapiProof.Store.N26Lazy.captureOf, hm] using hC
    by_cases hd : C.name = "data"
    · refine ⟨(C.items.toList.zip C.parts.toList).map N26Rows.dataView, fun p k => ?_⟩
      have h1 := FvapiProof.Store.N26Assembly.sectionWindow_some mt inv src.acks src.accepted
        e.chunkBytes C hC' p k
      have h2 := FvapiProof.Store.N26Assembly.dataParts_some mt inv src.acks src.accepted
        e.chunkBytes C hC' hd p k
      rw [hd, sectionWindow_data] at h1
      rw [dataParts_some_eq] at h2
      rw [hreg, N26Rows.sectionRows_view, N26Rows.sectionViews_shape, hm]
      simp only [hd, ↓reduceIte]
      rw [← List.zip_unzip (ObservePages.dataWindow _ _ _ _ _ _ _ _), List.unzip_fst,
        List.unzip_snd, h1, h2, ← zip_take, ← zip_drop, List.map_take, List.map_drop]
    · refine ⟨C.items.toList.map N26Rows.valView, fun p k => ?_⟩
      rw [hreg, N26Rows.sectionRows_view, N26Rows.sectionViews_shape, hm]
      simp only [hd, ↓reduceIte]
      rw [FvapiProof.Store.N26Assembly.sectionWindow_some mt inv src.acks src.accepted e.chunkBytes
        C hC' p k, List.map_take, List.map_drop]

/-- SW-N26s c4 on the held route: section i's batched plan = its wide row plan at every batch
size. -/
theorem sourceBatchPlan_held (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {e : DevTransfer.Transfer} {src : DevTransfer.ObsSource} (hok : SourceOK src e.chunkBytes)
    (hcap : AllCaptured src e) {i : Nat} (hi : i < e.sections.size) (position limit b : Nat) :
    (ObservePage.sourceBatchPlan src e.id e.sections[i].name e.chunkBytes
        e.sections[i].items.size position limit b).map
        batchOut =
      (ObservePage.sourceRowsPlan src e.id e.sections[i].name e.chunkBytes
        e.sections[i].items.size position limit).map
        pageOut := by
  obtain ⟨L, hL⟩ := held_windowed hok hcap hi
  exact sourceBatchPlan_windowed S shape src e.id _ e.chunkBytes _ position limit b L hL

/-- SW-N26s c4, the writer on the held route: a batched plan's drained bytes = the frozen
`writeFrame`'s for the page it denotes at every batch size (E-A58 premise S + E-A28). -/
theorem sourceBatchPlan_held_bytes (S : StreamedSha)
    (shape : FvapiSpec.Store.Formats.Sha256Output32) {e : DevTransfer.Transfer}
    {src : DevTransfer.ObsSource} (hchunk : FvapiProof.Store.N26Lazy.ChunkOK e)
    (hok : SourceOK src e.chunkBytes) (hcap : AllCaptured src e) {i : Nat}
    (hi : i < e.sections.size) (position limit b : Nat) {bp : BatchPlan}
    (hbp : ObservePage.sourceBatchPlan src e.id e.sections[i].name e.chunkBytes
      e.sections[i].items.size position limit b = some bp) :
    batchBytes bp = frameBytes (ObservePage.FramePlan.batch bp).denote.1
      (ObservePage.FramePlan.batch bp).denote.2 := by
  have h := sourceBatchPlan_held S shape hok hcap hi position limit b
  rw [hbp] at h
  cases hrp : ObservePage.sourceRowsPlan src e.id e.sections[i].name e.chunkBytes
      e.sections[i].items.size position limit with
  | none =>
    rw [hrp] at h
    simp at h
  | some pp =>
    rw [hrp] at h
    simp only [Option.map_some, Option.some.injEq, batchOut, pageOut, Prod.mk.injEq] at h
    obtain ⟨-, -, -, -, hbytes, hden⟩ := h
    obtain ⟨hu, hparts⟩ := sourceRowsPlan_ok hchunk hok hcap hi position limit hrp
    rw [hbytes, hden, pageBytes_eq S shape pp hu hparts]

end FvapiProof.Store.N26Batch
