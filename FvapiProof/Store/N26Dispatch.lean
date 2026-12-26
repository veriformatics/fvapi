import FvapiProof.Store.N26Batch
import FvapiProof.Store.N26Inline
import FvapiProof.Store.N26Sites
import FvapiProof.Store.N26Start

/-! Store walks SW-N26s c4 (contract v2.4 K3), the dispatch switch: `DevRuntime.dispatchStreamed
backend b` serves a lazy transfer's page as a batched plan (`ObservePage.sourceBatchPlan` at batch
size `b`); every other frame = `dispatch`'s response. On a held transfer (`HeldLazy`), under E-A58
premise S + E-A28, at every `b`: the outcome = `dispatch`'s, failure included, with the same next
state (the frontier advanced by the same count) and the plan standing for the reply
(`dispatchStreamed_denote`); every plan's bytes (`planBytes`) = the frozen `writeFrame`'s for that
reply (`dispatchStreamed_bytes`); a page request gets its page or the typed `invalid`, by the
request alone (`dispatchStreamed_served`). S enters through `N26Batch.sourceBatchPlan_held`, whose
outcome includes the drained bytes. `planBytes` + `frameBytes` are pure transcriptions of the IO
writers: their binding to the bytes on the wire rests on tests, an inline reply's is proved
(`N26Inline.write_inline`). -/

namespace FvapiProof.Store.N26Dispatch

open Fvapi.Json Fvapi.Store Fvapi.Store.ObserveEmit FvapiProof.Store.N26Emit
  FvapiProof.Store.N26Batch
open FvapiProof.Store.N26Lazy (HeldLazy AllCaptured SourceOK lazyOf)
open FvapiProof.Store.N26Sites (respFrame)
open FvapiProof.Store.N26Start (Ready Answer)
open FvapiProof.Store.N26Inline (inlineBytes inlineBytes_eq frame_size)

open private Fvapi.Store.DevRuntime.lazyPage Fvapi.Store.DevRuntime.lazyPagePlan
  Fvapi.Store.DevRuntime.diagnosticPage Fvapi.Store.DevRuntime.diagnosticPagePlan
  Fvapi.Store.DevRuntime.planOf Fvapi.Store.DevRuntime.pageRoute
  Fvapi.Store.DevRuntime.validateTransport from Fvapi.Store.DevRuntime

/-! ## Frames + the page route -/

/-- A plan as the frame it stands for. -/
def planFrame (r : DevRuntime.State × ObservePage.FramePlan) :
    DevRuntime.State × Value × List DevProtocol.Attachment :=
  (r.1, r.2.denote)

theorem except_map_planOf (x : Except DevRuntime.Trap DevRuntime.Response) :
    (x.map Fvapi.Store.DevRuntime.planOf).map planFrame = x.map respFrame := by
  cases x <;> rfl

theorem pageRoute_some {st : DevRuntime.State} {frame : DevProtocol.Frame}
    {t : DevTransfer.Transfer} {source : DevTransfer.ObsSource}
    (h : Fvapi.Store.DevRuntime.pageRoute st frame = some (t, source)) :
    textAt frame.header "op" = "diagnostic-page" ∧ ∃ schema,
      Fvapi.Store.DevRuntime.validateTransport frame = .ok schema ∧ Denotes schema frame.header ∧
      st.transfer = some t ∧ t.source = some source := by
  unfold Fvapi.Store.DevRuntime.pageRoute at h
  by_cases hop : textAt frame.header "op" = "diagnostic-page"
  · refine ⟨hop, ?_⟩
    cases hv : Fvapi.Store.DevRuntime.validateTransport frame with
    | error e => exact absurd h (by simp [hop, hv])
    | ok schema =>
      by_cases hd : Denotes schema frame.header
      · cases ht : st.transfer with
        | none => exact absurd h (by simp [hop, hv, hd, ht])
        | some t' =>
          cases hs : t'.source with
          | none => exact absurd h (by simp [hop, hv, hd, ht, hs])
          | some s =>
            simp only [hop, hv, hd, ht, hs, ↓reduceIte, Option.map_some, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨schema, rfl, hd, rfl, hs⟩
      · exact absurd h (by simp [hop, hv, hd])
  · exact absurd h (by simp [hop])

/-- A `diagnostic-page` frame that passes the transport checks (E-A24b): any other one ends in
usage rc 2 or the typed `invalid` before a page is read. -/
def PageFrame (frame : DevProtocol.Frame) : Prop :=
  textAt frame.header "op" = "diagnostic-page" ∧ ∃ schema,
    Fvapi.Store.DevRuntime.validateTransport frame = .ok schema ∧ Denotes schema frame.header

/-- The streamed page route is taken exactly by such a frame on a held transfer with a source. -/
theorem pageRoute_iff {st : DevRuntime.State} {frame : DevProtocol.Frame}
    {t : DevTransfer.Transfer} {source : DevTransfer.ObsSource} :
    Fvapi.Store.DevRuntime.pageRoute st frame = some (t, source) ↔
      PageFrame frame ∧ st.transfer = some t ∧ t.source = some source := by
  constructor
  · intro h
    obtain ⟨op, schema, valid, denotes, held, sourced⟩ := pageRoute_some h
    exact ⟨⟨op, schema, valid, denotes⟩, held, sourced⟩
  · rintro ⟨⟨op, schema, valid, denotes⟩, held, sourced⟩
    simp [Fvapi.Store.DevRuntime.pageRoute, op, valid, denotes, held, sourced]

/-! ## The batched plan on a held transfer -/

/-- Section `i` of a held transfer: the batched plan at any batch size and the wide row plan agree
on the count and the reply (`sourceBatchPlan_held`, projected). -/
theorem batch_agree (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {e : DevTransfer.Transfer} {src : DevTransfer.ObsSource} (hok : SourceOK src e.chunkBytes)
    (hcap : AllCaptured src e) {i : Nat} (hi : i < e.sections.size) (position limit b : Nat) :
    (ObservePage.sourceBatchPlan src e.id e.sections[i].name e.chunkBytes
        e.sections[i].items.size position limit b).map
        (fun bp => (bp.count, (ObservePage.FramePlan.batch bp).denote)) =
      (ObservePage.sourceRowsPlan src e.id e.sections[i].name e.chunkBytes
        e.sections[i].items.size position limit).map
        (fun pp => (pp.count, (ObservePage.FramePlan.page pp).denote)) := by
  have h := congrArg (Option.map fun o => (o.1, o.2.2.2.2.2))
    (sourceBatchPlan_held S shape hok hcap hi position limit b)
  simpa only [Option.map_map, Function.comp_def, batchOut, pageOut] using h

/-- `lazyPagePlan` at batch size `b` = `lazyPage`, as frames, wherever the batched plan agrees with
the wide row plan on the count and the reply. -/
theorem lazyPagePlan_denote (shape : FvapiSpec.Store.Formats.Sha256Output32) (b : Nat)
    (st : DevRuntime.State) (t : DevTransfer.Transfer) (source : DevTransfer.ObsSource) (i : Nat)
    (sect : DevTransfer.Section) (position : Nat)
    (hagree : (ObservePage.sourceBatchPlan source t.id sect.name t.chunkBytes (t.totals.getD i 0)
        position (min DevTransfer.pageBytes t.limit) b).map
        (fun bp => (bp.count, (ObservePage.FramePlan.batch bp).denote)) =
      (ObservePage.sourceRowsPlan source t.id sect.name t.chunkBytes (t.totals.getD i 0)
        position (min DevTransfer.pageBytes t.limit)).map
        (fun pp => (pp.count, (ObservePage.FramePlan.page pp).denote))) :
    (Fvapi.Store.DevRuntime.lazyPagePlan b st t source i sect position).map planFrame =
      (Fvapi.Store.DevRuntime.lazyPage st t source i sect position).map respFrame := by
  unfold Fvapi.Store.DevRuntime.lazyPagePlan Fvapi.Store.DevRuntime.lazyPage
  rw [← FvapiProof.Store.N26Rows.sourceRowsPlan_denote shape, ← hagree]
  cases ObservePage.sourceBatchPlan source t.id sect.name t.chunkBytes (t.totals.getD i 0)
      position (min DevTransfer.pageBytes t.limit) b with
  | none => rfl
  | some bp => rfl

/-- `diagnosticPagePlan` at batch size `b` = `diagnosticPage`, as frames, on a held transfer: the
same checks, the page through `lazyPagePlan_denote` + `batch_agree`. -/
theorem diagnosticPagePlan_denote (S : StreamedSha)
    (shape : FvapiSpec.Store.Formats.Sha256Output32) (b : Nat) (st : DevRuntime.State)
    (t : DevTransfer.Transfer) (source : DevTransfer.ObsSource) (header : Value)
    (hs : t.source = some source) (ht : HeldLazy t) :
    (Fvapi.Store.DevRuntime.diagnosticPagePlan b st t source header).map planFrame =
      (Fvapi.Store.DevRuntime.diagnosticPage st t header).map respFrame := by
  obtain ⟨e, src, rfl, -, -, hok, hcap⟩ := ht
  have hsrc : src = source := by simpa [lazyOf] using hs
  subst hsrc
  unfold Fvapi.Store.DevRuntime.diagnosticPagePlan Fvapi.Store.DevRuntime.diagnosticPage
  by_cases h1 : textAt header "transfer_id" = (lazyOf e src).id
  · cases h2 : (lazyOf e src).sections.findIdx?
        (fun sect => sect.name == textAt header "section") with
    | none => simp [h1, h2] <;> rfl
    | some index =>
      by_cases h3 : (lazyOf e src).sections[index]!.frontier < numberAt header "position"
      · simp [h1, h2, h3] <;> rfl
      · obtain ⟨hi, -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp h2
        have hi' : index < e.sections.size := by simpa [lazyOf] using hi
        have hname : (lazyOf e src).sections[index]!.name = e.sections[index].name := by
          simp [lazyOf, getElem!_pos, hi']
        have hag := batch_agree S shape hok hcap hi' (numberAt header "position")
          (min DevTransfer.pageBytes (lazyOf e src).limit) b
        rw [← hname, ← FvapiProof.Store.N26Lazy.lazyOf_total e src index hi'] at hag
        simp [h1, h2, h3, hs, lazyPagePlan_denote shape b st (lazyOf e src) src index _ _ hag]
  · simp [h1] <;> rfl

/-- A routed page frame is `diagnosticPage`'s in the frozen dispatch. -/
theorem dispatch_page {backend : DevRuntime.Backend} {st : DevRuntime.State}
    {frame : DevProtocol.Frame} {t : DevTransfer.Transfer} {source : DevTransfer.ObsSource}
    (hr : Fvapi.Store.DevRuntime.pageRoute st frame = some (t, source)) :
    DevRuntime.dispatch backend st frame =
      Fvapi.Store.DevRuntime.diagnosticPage st t frame.header := by
  obtain ⟨hop, schema, hv, hd, ht, -⟩ := pageRoute_some hr
  have hv' : Fvapi.Store.DevRuntime.validateTransport frame = pure schema := hv
  unfold DevRuntime.dispatch
  simp [hop, hv', hd, ht]

/-- SW-N26s c4 (contract v2.4 K3): the batched dispatch = the frozen dispatch, as frames (same
outcome, failure included; same next state; the plan standing for the reply), at every batch size
`b`, wherever the held transfer meets the held invariant (`hheld`), under E-A58 premise S +
E-A28. -/
theorem dispatchStreamed_denote (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (backend : DevRuntime.Backend) (b : Nat) (st : DevRuntime.State) (frame : DevProtocol.Frame)
    (hheld : ∀ t, st.transfer = some t → t.source.isSome → HeldLazy t) :
    (DevRuntime.dispatchStreamed backend b st frame).map planFrame =
      (DevRuntime.dispatch backend st frame).map respFrame := by
  unfold DevRuntime.dispatchStreamed
  cases hr : Fvapi.Store.DevRuntime.pageRoute st frame with
  | none => exact except_map_planOf _
  | some ts =>
    obtain ⟨t, source⟩ := ts
    obtain ⟨-, -, -, -, ht, hs⟩ := pageRoute_some hr
    rw [dispatch_page hr]
    exact diagnosticPagePlan_denote S shape b st t source frame.header hs
      (hheld t ht (by rw [hs]; rfl))

/-- SW-N26b, B3 at the shipped dispatch: every page request that passes the transport checks on a
ready transfer is answered (`N26Start.Answer`) at every batch size: the contract's page where the
transfer holds the section + position asked for, the typed `invalid` otherwise, never a trap. -/
theorem dispatchStreamed_served (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (backend : DevRuntime.Backend) (b : Nat) {st : DevRuntime.State} {frame : DevProtocol.Frame}
    {t : DevTransfer.Transfer} (page : PageFrame frame) (held : st.transfer = some t)
    (sourced : t.source.isSome = true) (ready : Ready t) :
    ∃ s' plan, DevRuntime.dispatchStreamed backend b st frame = .ok (s', plan) ∧
      Answer t st frame.header (s', plan.denote) := by
  obtain ⟨source, hs⟩ := Option.isSome_iff_exists.mp sourced
  have hden := dispatchStreamed_denote S shape backend b st frame fun t' ht' _ => by
    rw [held] at ht'
    cases ht'
    exact ready.held
  obtain ⟨r, hrun, answer⟩ := FvapiProof.Store.N26Start.page_served shape ready st frame.header
  rw [dispatch_page (pageRoute_iff.mpr ⟨page, held, hs⟩), hrun] at hden
  cases hout : DevRuntime.dispatchStreamed backend b st frame with
  | error e =>
    rw [hout] at hden
    cases hden
  | ok out =>
    rw [hout] at hden
    simp only [Except.map, planFrame, respFrame, Except.ok.injEq] at hden
    refine ⟨out.1, out.2, rfl, ?_⟩
    rw [hden]
    exact answer

/-! ## End to end: a batched page's bytes = the frozen writer's for `dispatch`'s reply -/

theorem lazyPagePlan_batch {b : Nat} {st : DevRuntime.State} {t : DevTransfer.Transfer}
    {source : DevTransfer.ObsSource} {i : Nat} {sect : DevTransfer.Section} {position : Nat}
    {s' : DevRuntime.State} {bp : BatchPlan}
    (ran : Fvapi.Store.DevRuntime.lazyPagePlan b st t source i sect position =
      .ok (s', .batch bp)) :
    ObservePage.sourceBatchPlan source t.id sect.name t.chunkBytes (t.totals.getD i 0) position
      (min DevTransfer.pageBytes t.limit) b = some bp := by
  unfold Fvapi.Store.DevRuntime.lazyPagePlan at ran
  cases hp : ObservePage.sourceBatchPlan source t.id sect.name t.chunkBytes (t.totals.getD i 0)
      position (min DevTransfer.pageBytes t.limit) b with
  | none =>
    rw [hp] at ran
    cases ran
  | some q =>
    rw [hp] at ran
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
      ObservePage.FramePlan.batch.injEq] at ran
    rw [ran.2]

theorem diagnosticPagePlan_batch {b : Nat} {st : DevRuntime.State} {t : DevTransfer.Transfer}
    {source : DevTransfer.ObsSource} {hdr : Value} {s' : DevRuntime.State} {bp : BatchPlan}
    (ran : Fvapi.Store.DevRuntime.diagnosticPagePlan b st t source hdr = .ok (s', .batch bp)) :
    ∃ index, ∃ hi : index < t.sections.size, ∃ position,
      ObservePage.sourceBatchPlan source t.id t.sections[index].name t.chunkBytes
        (t.totals.getD index 0) position (min DevTransfer.pageBytes t.limit) b = some bp := by
  unfold Fvapi.Store.DevRuntime.diagnosticPagePlan at ran
  by_cases h1 : textAt hdr "transfer_id" = t.id
  · cases h2 : t.sections.findIdx? (fun sect => sect.name == textAt hdr "section") with
    | none => simp [h1, h2, Fvapi.Store.DevRuntime.planOf, pure, Except.pure] at ran
    | some index =>
      obtain ⟨hi, -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp h2
      by_cases h3 : t.sections[index]!.frontier < numberAt hdr "position"
      · simp [h1, h2, h3, Fvapi.Store.DevRuntime.planOf, pure, Except.pure] at ran
      · simp only [h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte] at ran
        have hp := lazyPagePlan_batch ran
        rw [getElem!_pos t.sections index hi] at hp
        exact ⟨index, hi, _, hp⟩
  · simp [h1, Fvapi.Store.DevRuntime.planOf, pure, Except.pure] at ran

/-- The bytes `ObservePage.write` writes for a plan, each form by its own writer; `none` = it throws
before writing. -/
def planBytes : ObservePage.FramePlan → Option (List UInt8)
  | .reply (.value header attachments) => valueBytes header attachments
  | .reply (.inline r) => inlineBytes r
  | .page pp => pageBytes pp
  | .batch bp => batchBytes bp

/-- The shipped dispatch plans every page as a batch, never as a wide plan (the oracle). -/
theorem dispatchStreamed_batched {backend : DevRuntime.Backend} {b : Nat} {st s' : DevRuntime.State}
    {frame : DevProtocol.Frame} {pp : PagePlan} :
    DevRuntime.dispatchStreamed backend b st frame ≠ .ok (s', .page pp) := by
  intro ran
  unfold DevRuntime.dispatchStreamed at ran
  cases hr : Fvapi.Store.DevRuntime.pageRoute st frame with
  | none =>
    rw [hr] at ran
    cases hx : DevRuntime.dispatch backend st frame with
    | error e => rw [hx] at ran; cases ran
    | ok r =>
      rw [hx] at ran
      simp [Except.map, Fvapi.Store.DevRuntime.planOf] at ran
  | some ts =>
    obtain ⟨t, source⟩ := ts
    rw [hr] at ran
    dsimp only at ran
    unfold Fvapi.Store.DevRuntime.diagnosticPagePlan at ran
    by_cases h1 : textAt frame.header "transfer_id" = t.id
    · cases h2 : t.sections.findIdx? (fun sect => sect.name == textAt frame.header "section") with
      | none => simp [h1, h2, Fvapi.Store.DevRuntime.planOf, pure, Except.pure] at ran
      | some index =>
        by_cases h3 : t.sections[index]!.frontier < numberAt frame.header "position"
        · simp [h1, h2, h3, Fvapi.Store.DevRuntime.planOf, pure, Except.pure] at ran
        · simp only [h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte] at ran
          unfold Fvapi.Store.DevRuntime.lazyPagePlan at ran
          cases hp : ObservePage.sourceBatchPlan source t.id t.sections[index]!.name t.chunkBytes
              (t.totals.getD index 0) (numberAt frame.header "position")
              (min DevTransfer.pageBytes t.limit) b with
          | none => rw [hp] at ran; cases ran
          | some q => rw [hp] at ran; simp [pure, Except.pure] at ran
    · simp [h1, Fvapi.Store.DevRuntime.planOf, pure, Except.pure] at ran

/-- SW-N26s, end to end at the model level: at every batch size `b`, `dispatchStreamed`'s outcome =
`dispatch`'s (same next state, the plan standing for the reply), and the plan's bytes, whatever its
form, = the frozen `writeFrame`'s for `dispatch`'s reply — under E-A58 premise S (bounded chunks) +
E-A28, wherever the held transfer meets the held invariant (`HeldLazy`). `planBytes` + `frameBytes`
model the IO writers; their binding to the bytes on the wire rests on tests, for an inline reply on
`N26Inline.write_inline`. -/
theorem dispatchStreamed_bytes (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (backend : DevRuntime.Backend) (b : Nat) (st : DevRuntime.State) (frame : DevProtocol.Frame)
    (hheld : ∀ t, st.transfer = some t → t.source.isSome → HeldLazy t)
    {s' : DevRuntime.State} {plan : ObservePage.FramePlan}
    (ran : DevRuntime.dispatchStreamed backend b st frame = .ok (s', plan)) :
    ∃ r, DevRuntime.dispatch backend st frame = .ok r ∧ r.state = s' ∧
      (r.header, r.attachments) = plan.denote ∧
      planBytes plan = frameBytes r.header r.attachments := by
  have hden := dispatchStreamed_denote S shape backend b st frame hheld
  rw [ran] at hden
  cases hd : DevRuntime.dispatch backend st frame with
  | error e =>
    rw [hd] at hden
    cases hden
  | ok r =>
    rw [hd] at hden
    simp only [Except.map, planFrame, respFrame, Except.ok.injEq, Prod.mk.injEq] at hden
    obtain ⟨hst, hhd⟩ := hden
    refine ⟨r, rfl, hst.symm, hhd.symm, ?_⟩
    have same : frameBytes plan.denote.1 plan.denote.2 = frameBytes r.header r.attachments :=
      congrArg (fun f : Value × List DevProtocol.Attachment => frameBytes f.1 f.2) hhd
    match plan, ran, hhd, same with
    | .reply (.value header attachments), _, _, same =>
      exact (valueBytes_eq header attachments).trans same
    | .reply (.inline i), _, _, same => exact (inlineBytes_eq S i).trans same
    | .page pp, ran, _, _ => exact (dispatchStreamed_batched ran).elim
    | .batch bp, ran, _, same =>
      refine Eq.trans ?_ same
      unfold DevRuntime.dispatchStreamed at ran
      cases hr : Fvapi.Store.DevRuntime.pageRoute st frame with
      | none =>
        rw [hr] at ran
        cases hx : DevRuntime.dispatch backend st frame with
        | error e => rw [hx] at ran; cases ran
        | ok r' =>
          rw [hx] at ran
          simp [Except.map, Fvapi.Store.DevRuntime.planOf] at ran
      | some ts =>
        obtain ⟨t, source⟩ := ts
        rw [hr] at ran
        obtain ⟨-, -, -, -, ht, hs⟩ := pageRoute_some hr
        obtain ⟨e, src, rfl, -, hchunk, hok, hcap⟩ := hheld t ht (by rw [hs]; rfl)
        obtain ⟨index, hi, position, hp⟩ := diagnosticPagePlan_batch ran
        have hsrc : src = source := by simpa [lazyOf] using hs
        subst hsrc
        have hi' : index < e.sections.size := by simpa [lazyOf] using hi
        have hname : (lazyOf e src).sections[index].name = e.sections[index].name := by
          simp [lazyOf]
        have htot : (lazyOf e src).totals.getD index 0 = e.sections[index].items.size :=
          FvapiProof.Store.N26Lazy.lazyOf_total e src index hi'
        rw [hname, htot] at hp
        exact sourceBatchPlan_held_bytes S shape hchunk hok hcap hi' position _ b hp

/-! ## An inline reply fits its frame: `write_inline`'s premise, met by both sites -/

/-- An inline reply's counted header size = its frame's cost. -/
theorem frame_cost (S : StreamedSha) (r : ObserveReply.Inline) :
    DevTransfer.pageCost r.denote.1 r.denote.2 =
      some (r.frame.1, (r.denote.2.map fun a => a.data.size).sum) := by
  obtain ⟨complete, header, size⟩ := frame_size S r
  unfold DevTransfer.pageCost
  simp only [FvapiProof.Json.Size.printSize_eq]
  rw [header, size]

theorem observe_frame (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {machine : ModelIO.Machine} {r : ObserveReply.Inline}
    (inv : FvapiProof.Store.N22Unique.RuntimeInv machine.persistence.core)
    (found : ObserveReply.observe machine = some r) : r.frame.1 ≤ 16777216 := by
  have frozen := FvapiProof.Store.N26Sites.inlineObserve_eq shape machine inv
  rw [found] at frozen
  unfold FvapiProof.Store.N26Sites.observeFrozen at frozen
  cases encoded : ModelObserve.encode (machine.map ModelTables.Tables.project) with
  | error _ => rw [encoded] at frozen; cases frozen
  | ok inline =>
    rw [encoded] at frozen
    simp only [Except.map, Option.map_some, Except.ok.injEq, Option.map_eq_some_iff,
      Option.filter_eq_some_iff] at frozen
    obtain ⟨o, ⟨-, small⟩, same⟩ := frozen
    simp only [ObserveReply.Reply.value.injEq] at same
    rw [same.1, same.2, frame_cost S r] at small
    exact of_decide_eq_true small

theorem stop_frame (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {pending : DevRuntime.Deferred} {machine : ModelIO.Machine} {stopId : Nat}
    {point : PausePoint} {r : ObserveReply.Inline}
    (inv : FvapiProof.Store.N22Unique.RuntimeInv machine.persistence.core)
    (found : DevRuntime.ModelOps.inlineStop pending machine stopId point = some r) :
    r.frame.1 ≤ 16777216 := by
  have frozen := FvapiProof.Store.N26Sites.inlineStop_eq shape pending machine stopId point inv
  rw [found] at frozen
  unfold DevRuntime.ModelOps.inlineStopFrozen at frozen
  cases encoded : ModelObserve.encode (machine.map ModelTables.Tables.project) with
  | error _ => rw [encoded] at frozen; cases frozen
  | ok inline =>
    rw [encoded] at frozen
    cases inline with
    | none => cases frozen
    | some o =>
      simp only [bind, Except.bind, pure, Except.pure, Option.map_some, Except.ok.injEq] at frozen
      split at frozen
      · rename_i bytes data counted
        split at frozen
        · rename_i fits
          have cost := frame_cost S r
          rw [← Option.some.inj frozen] at cost
          rw [cost] at counted
          cases counted
          simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
          exact fits.1
        · cases frozen
      · cases frozen

#print axioms dispatchStreamed_denote
#print axioms dispatchStreamed_served
#print axioms observe_frame
#print axioms stop_frame
#print axioms dispatchStreamed_bytes

end FvapiProof.Store.N26Dispatch
