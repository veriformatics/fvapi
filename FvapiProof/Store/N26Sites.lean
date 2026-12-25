import FvapiProof.Store.N26Build
import Fvapi.Store.DevRuntime

/-! Store walks SW-N26a + s, the driver sites: the shipped `observe` (model arm) and `pausedFrame`
decide the inline reply on counts and hold the frozen machine alone. Each stands for its frozen form
(the frozen encoder over the projection, materialized before its guards; the observe's complete
header held to the frame's cap) on every machine carrying the runtime identity invariant; E-A28
`Sha256Output32` stays a theorem argument. -/

namespace FvapiProof.Store.N26Sites

open Fvapi.Json Fvapi.Store Fvapi.Store.ModelTables Fvapi.Store.DevRuntime
open Fvapi.Store.ObserveReply (Inline Reply)
open Fvapi.Store.ObserveSize (objSize memberSize arrSize)
open FvapiProof.Store.N26Size FvapiProof.Store.N26Build
open FvapiProof.Store.N22Unique (RuntimeInv)

open private Fvapi.Store.DevRuntime.ModelOps.pendingCore
  Fvapi.Store.DevRuntime.ModelOps.pendingValue from Fvapi.Store.DevModel
open private Fvapi.Store.DevProtocol.attachmentMeta from Fvapi.Store.DevProtocol
open private Fvapi.Store.ModelObserve.Arena Fvapi.Store.ModelObserve.Arena.attachments
  from Fvapi.Store.ModelObserve
open private Fvapi.Store.DevRuntime.observe Fvapi.Store.DevRuntime.observeWith
  Fvapi.Store.DevRuntime.observeInline Fvapi.Store.DevRuntime.checked
  Fvapi.Store.DevRuntime.observeSchema
  from Fvapi.Store.DevRuntime

/-- `completeHeader` on a code-built object: its members minus `blobs`, plus the outer blobs. -/
theorem completeHeader_object (ms : List (String × Value))
    (atts : List DevProtocol.Attachment) :
    DevProtocol.completeHeader (Value.object ms) atts =
      .ok (Value.object ((Value.sortMembers ms).filter (fun field => field.1 != "blobs") ++
        [("blobs", .arr (atts.map Fvapi.Store.DevProtocol.attachmentMeta))])) := rfl

/-- The completed header's printed size from its members' sizes (none named `blobs`). -/
theorem completed_size (ms : List (String × Value)) (blobs : Value)
    (noBlobs : ∀ m ∈ ms, (m.1 != "blobs") = true) :
    printSize (Value.object ((Value.sortMembers ms).filter (fun field => field.1 != "blobs") ++
        [("blobs", blobs)])) =
      objSize ((ms.map fun m => memberSize m.1 (printSize m.2)).sum +
        memberSize "blobs" (printSize blobs)) (ms.length + 1) := by
  have perm : (Value.sortMembers ms).Perm ms := by
    unfold Value.sortMembers
    exact List.mergeSort_perm _ _
  have keep : (Value.sortMembers ms).filter (fun field => field.1 != "blobs") =
      Value.sortMembers ms :=
    List.filter_eq_self.mpr fun m inside => noBlobs m (perm.mem_iff.mp inside)
  rw [keep, printSize_object, List.map_append, List.sum_append, List.length_append,
    perm_sum (perm.map _), perm.length_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, Nat.add_zero, Nat.zero_add]

theorem printSize_str (s : String) : printSize (.str s) = strSize s := by
  simp only [printSize]

/-- `pendingSize` = the full pending value's printed size. -/
theorem pendingSize_eq (pending : Deferred) (machine : ModelIO.Machine) :
    ModelOps.pendingSize pending machine =
      printSize (Fvapi.Store.DevRuntime.ModelOps.pendingValue pending machine) := by
  unfold ModelOps.pendingSize Fvapi.Store.DevRuntime.ModelOps.pendingValue
    ObserveReply.pendingObject
  cases Fvapi.Store.DevRuntime.ModelOps.pendingCore pending machine with
  | nil =>
    simp only [printSize_object, List.map_nil, List.sum_nil, List.length_nil]
    rfl
  | cons op rest =>
    simp only [printSize_object, printSize_arr, foldl_pair strSize, List.map_cons, List.sum_cons,
      List.length_cons, List.map_map, List.length_map, Function.comp_def, printSize_str,
      Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]

/-- The inline stopped frame's exact cost, from counts: its completed header's printed size
(`stopSize` over the observation's printed size + the outer blobs' sizes) and its raw bytes. -/
theorem stop_pageCost (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat)
    (point : PausePoint) (observation : Value) (atts : List DevProtocol.Attachment) :
    DevTransfer.pageCost (ModelOps.stopHeader pending machine stopId point observation) atts =
      some (ModelOps.stopSize pending machine stopId point (printSize observation)
          ((atts.map fun a => printSize (Fvapi.Store.DevProtocol.attachmentMeta a)).sum,
            atts.length),
        (atts.map fun a => a.data.size).sum) := by
  unfold DevTransfer.pageCost ModelOps.stopHeader ObserveReply.Stop.header
  rw [completeHeader_object]
  simp only []
  rw [← FvapiProof.Json.Size.printSize_eq, completed_size _ _ (by
    intro m inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]
  unfold ModelOps.stopSize ObserveReply.stoppedValue
  rw [show ObserveReply.pendingObject (ModelOps.stopOf pending machine stopId point).core
    (ModelOps.stopOf pending machine stopId point).accepted =
      Fvapi.Store.DevRuntime.ModelOps.pendingValue pending machine from rfl]
  simp only [ModelOps.stopOf, printSize_object, printSize_arr, pendingSize_eq, printSize_int,
    printSize_str, foldl_pair (fun ack : Acknowledgment => strSize ack.ticket),
    FvapiProof.Store.Hist.map_eq, FvapiProof.Store.Hist.toList_def, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.map_map,
    List.map_reverse, List.sum_reverse_nat, List.length_map, List.length_reverse,
    Function.comp_def, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

/-- The complete inline observe header's size from counts (`ObserveReply.observeSize`) = its frame's
cost. -/
theorem observe_pageCost (observation : Value) (atts : List DevProtocol.Attachment)
    (tally : Nat × ObserveSize.Count) (inner : tally.1 = printSize observation)
    (metadata : tally.2.metadata =
      (atts.map fun a => printSize (Fvapi.Store.DevProtocol.attachmentMeta a)).sum)
    (distinct : tally.2.distinct = atts.length) :
    DevTransfer.pageCost (DevRender.ok "observe" observation) atts =
      some (ObserveReply.observeSize tally, (atts.map fun a => a.data.size).sum) := by
  unfold DevTransfer.pageCost DevRender.ok
  rw [completeHeader_object]
  simp only []
  rw [← FvapiProof.Json.Size.printSize_eq, completed_size _ _ (by
    intro m inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl <;> (dsimp only; decide))]
  unfold ObserveReply.observeSize
  simp only [inner, metadata, distinct, printSize_arr, printSize_str, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.length_map, List.map_map,
    Function.comp_def, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

/-- What the counts of a machine that fits say of the frozen encoder's value. -/
theorem fit_facts (shape : FvapiSpec.Store.Formats.Sha256Output32) (machine : ModelIO.Machine)
    (hfits : ObserveSize.fits machine = true) :
    (ObserveSize.tallyCut machine).1 = printSize (observationR (machine.map Tables.project)
        (windowsR (machine.map Tables.project)).1 (windowsR (machine.map Tables.project)).2) ∧
      (ObserveSize.tallyCut machine).2.metadata =
        ((Fvapi.Store.ModelObserve.Arena.attachments
          (windowsR (machine.map Tables.project)).1).map fun a =>
            printSize (Fvapi.Store.DevProtocol.attachmentMeta a)).sum ∧
      (ObserveSize.tallyCut machine).2.distinct = (Fvapi.Store.ModelObserve.Arena.attachments
        (windowsR (machine.map Tables.project)).1).length ∧
      (ObserveSize.tallyCut machine).2.data = ((Fvapi.Store.ModelObserve.Arena.attachments
        (windowsR (machine.map Tables.project)).1).map fun a => a.data.size).sum := by
  rw [(tallyCut_spec machine).2 hfits]
  have small := small_of_fits machine hfits
  obtain ⟨hPrinted, hData, hLen, hMeta⟩ := tally_exact shape machine small
  have wide := (arena_inv machine).wide
  have smallAtts := atts_small machine small
  refine ⟨by rw [FvapiProof.Json.Size.printSize_eq, hPrinted], ?_, hLen, hData⟩
  rw [hMeta]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact (attachmentMeta_size shape a (wide a ha) (smallAtts a ha)).symm

/-- SW-N26a + s, stop site: the count-first inline stopped reply stands for the frozen one (the
frozen encoder's value wrapped, then fitted), on every machine carrying the runtime identity
invariant: the same branch at both guards, the same header + attachments on a fit. -/
theorem inlineStop_eq (shape : FvapiSpec.Store.Formats.Sha256Output32) (pending : Deferred)
    (machine : ModelIO.Machine) (stopId : Nat) (point : PausePoint)
    (inv : RuntimeInv machine.persistence.core) :
    ModelOps.inlineStopFrozen pending machine stopId point =
      .ok ((ModelOps.inlineStop pending machine stopId point).map Inline.denote) := by
  unfold ModelOps.inlineStop ModelOps.inlineStopFrozen
  simp only [encode_fits shape machine]
  by_cases hfits : ObserveSize.fits machine = true
  case neg =>
    have hfalse : ObserveSize.fitsOf machine.byteLimit (ObserveSize.tallyCut machine) = false := by
      rw [(tallyCut_spec machine).1]
      simpa using hfits
    have none_ : ObserveSize.fits machine = false := by simpa using hfits
    simp only [none_, hfalse, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    rfl
  obtain ⟨inner, metadata, distinct, data⟩ := fit_facts shape machine hfits
  have cut : ObserveSize.fitsOf machine.byteLimit (ObserveSize.tallyCut machine) = true := by
    rw [(tallyCut_spec machine).1]
    exact hfits
  simp only [hfits, cut, ↓reduceIte, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
    stop_pageCost, inner, metadata, distinct, data, Bool.and_eq_true, decide_eq_true_eq]
  split
  · simp only [Option.map_some, Inline.denote, build_eq machine inv]
    rfl
  · rfl

/-- The frozen inline observe under the frame's header cap (E-A57 §1): the frozen encoder's value,
unless its complete header passes 16 MiB. -/
def observeFrozen (machine : ModelIO.Machine) : Except String (Option Reply) :=
  (ModelObserve.encode (machine.map Tables.project)).map fun found =>
    (found.filter fun o => match DevTransfer.pageCost (DevRender.ok "observe" o.1) o.2 with
      | some (bytes, _) => bytes ≤ DevTransfer.pageBytes
      | none => false).map fun o => .value (DevRender.ok "observe" o.1) o.2

/-- SW-N26a + s, observe site: the count-first inline observe reply stands for the frozen one, on
every machine carrying the runtime identity invariant. -/
theorem inlineObserve_eq (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (machine : ModelIO.Machine) (inv : RuntimeInv machine.persistence.core) :
    observeFrozen machine = .ok ((ObserveReply.observe machine).map fun r =>
      .value r.denote.1 r.denote.2) := by
  unfold observeFrozen ObserveReply.observe
  simp only [encode_fits shape machine]
  by_cases hfits : ObserveSize.fits machine = true
  case neg =>
    have hfalse : ObserveSize.fitsOf machine.byteLimit (ObserveSize.tallyCut machine) = false := by
      rw [(tallyCut_spec machine).1]
      simpa using hfits
    have none_ : ObserveSize.fits machine = false := by simpa using hfits
    simp only [none_, hfalse, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    rfl
  obtain ⟨inner, metadata, distinct, -⟩ := fit_facts shape machine hfits
  have cut : ObserveSize.fitsOf machine.byteLimit (ObserveSize.tallyCut machine) = true := by
    rw [(tallyCut_spec machine).1]
    exact hfits
  simp only [hfits, cut, ↓reduceIte, ↓reduceDIte, pure, Except.pure, Except.map, Option.filter_some,
    observe_pageCost _ _ _ inner metadata distinct, decide_eq_true_eq]
  split
  · simp only [Option.map_some, Inline.denote, build_eq machine inv]
  · rfl

/-! ## The sites -/

/-- What a stopped frame says: its reply's header + attachments, the driver's transfer fields. -/
def shown (x : Reply × Option DevTransfer.Transfer × Nat) :
    (Value × List DevProtocol.Attachment) × Option DevTransfer.Transfer × Nat := (x.1.denote, x.2)

/-- `pausedFrameWith` reads its inline seam at one argument and passes the reply on. -/
theorem pausedFrameWith_denote (f g : Deferred → ModelIO.Machine → Nat → PausePoint →
      Except Trap (Option Reply)) (state : DevRuntime.State) (pending : Deferred)
    (machine : ModelIO.Machine) (same : ∀ stopId point,
      (f pending machine stopId point).map (Option.map Reply.denote) =
        (g pending machine stopId point).map (Option.map Reply.denote)) :
    (ModelOps.pausedFrameWith f state pending machine).map shown =
      (ModelOps.pausedFrameWith g state pending machine).map shown := by
  unfold ModelOps.pausedFrameWith
  cases machine.stopped with
  | none => rfl
  | some stop =>
    obtain ⟨stopId, point⟩ := stop
    have here := same stopId point
    cases (state.config.any (·.captureMode == some true)) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
      cases hf : f pending machine stopId point <;> cases hg : g pending machine stopId point <;>
        rw [hf, hg] at here <;> simp only [Except.map] at here <;> try cases here
      · rfl
      · rename_i x y
        simp only [Except.ok.injEq] at here
        cases x <;> cases y <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at here
        · rfl
        · simp only [Option.some.injEq] at here
          simp only [pure, Except.pure, Except.map, shown, here]

/-- SW-N26a, stop-site seam: the shipped inline seam (behind N26-H's held check) = the frozen
stopped frame as a frame, on every machine carrying the runtime identity invariant. -/
theorem pausedFrame_eq (shape : FvapiSpec.Store.Formats.Sha256Output32) (state : DevRuntime.State)
    (pending : Deferred) (machine : ModelIO.Machine) (inv : RuntimeInv machine.persistence.core) :
    (ModelOps.pausedFrameWith ModelOps.inlineReply state pending machine).map shown =
    (ModelOps.pausedFrameWith (fun pending machine stopId point =>
        (ModelOps.inlineStopFrozen pending machine stopId point).map
          (Option.map fun o => .value o.1 o.2)) state pending machine).map shown := by
  refine pausedFrameWith_denote _ _ state pending machine fun stopId point => ?_
  rw [ModelOps.inlineReply, inlineStop_eq shape pending machine stopId point inv]
  simp only [Except.map, Option.map_map]
  rfl

/-- A response as the frame it writes: next state, header, attachments. -/
def respFrame (r : DevRuntime.Response) :
    DevRuntime.State × Value × List DevProtocol.Attachment :=
  (r.state, r.header, r.attachments)

/-- SW-N26a, observe-site seam: the shipped inline seam (behind N26-H's held check) = `observeWith`
over the frozen inline encoder under the header cap, as frames, whenever the machine it reads (the
state's, else the fresh one) carries the runtime identity invariant. -/
theorem observe_eq (shape : FvapiSpec.Store.Formats.Sha256Output32) (backend : Backend)
    (state : DevRuntime.State) (config : DevConfig.Config) (header : Value)
    (inv : RuntimeInv (state.model.getD (ModelIO.fresh config.observationEvents
      config.observationBytes config.observationWindows config.temporaries)).persistence.core) :
    (Fvapi.Store.DevRuntime.observeWith Fvapi.Store.DevRuntime.observeInline backend state config
        header).map respFrame =
      (Fvapi.Store.DevRuntime.observeWith observeFrozen backend state config header).map
        respFrame := by
  unfold Fvapi.Store.DevRuntime.observeWith Fvapi.Store.DevRuntime.observeInline
  cases backend with
  | pure => rfl
  | native _ => rfl
  | model =>
    simp only [inlineObserve_eq shape _ inv]
    generalize ObserveReply.observe _ = found
    cases found with
    | none => rfl
    | some r =>
      simp only [Option.map_some, bind, Except.bind, pure, Except.pure]
      cases Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.observeSchema header with
      | error _ => rfl
      | ok valid =>
        cases valid with
        | false => rfl
        | true =>
          by_cases paged : member header "paged" = some (.bool true) ∨
              config.captureMode = some true
          · simp only [paged, ↓reduceIte]
          · simp only [paged, ↓reduceIte, not_true_eq_false]
            rfl

universe u

/-- The inline stopped header = the pre-N26 `pausedFrame`'s inline header literal (ea3d6502
`Fvapi/Store/DevModel.lean:105–112`), field by field. -/
theorem stopHeader_eq (pending : Deferred) (machine : ModelIO.Machine) (stopId : Nat)
    (point : PausePoint) (observation : Value) :
    ModelOps.stopHeader pending machine stopId point observation =
      Value.object [("op", .str (textAt pending.request "op")), ("decision", .str "pending"),
        ("stopped", Value.object [("stop_id", .int stopId), ("hook", .str point.hook),
          ("role", .str point.role), ("occurrence", .int point.occurrence),
          ("pending", Fvapi.Store.DevRuntime.ModelOps.pendingValue pending machine)]),
        ("observation", observation),
        ("acknowledged", .arr (machine.acknowledged.map fun ack => .str ack.ticket))] := rfl

/-- The stopped metadata object = the pre-N26 `pausedFrame`'s `stopped` lambda (ea3d6502
`Fvapi/Store/DevModel.lean:105–107`), field by field. -/
theorem stoppedValue_eq (stopId : Nat) (point : PausePoint) (metadata : Value) :
    ObserveReply.stoppedValue stopId point metadata = Value.object [("stop_id", .int stopId),
      ("hook", .str point.hook), ("role", .str point.role),
      ("occurrence", .int point.occurrence), ("pending", metadata)] := rfl

/-- The five Option matchers whose generated helper SW-N26a renamed (`pausedFrame._sparseCasesOn_5`
→ `inlineStopFrozen._sparseCasesOn_5`, same hash def:2334663261:1385501301): each = its two case
equations (`some` → the first arm, `none` → the default arm). -/
theorem renamed_matchers :
    (∀ (motive : Option Entropy → Sort u) (h₁ : (a : Entropy) → motive (some a))
        (h₂ : (x : Option Entropy) → motive x),
      (∀ a, ModelOps.advanceEvaluation.match_1 motive (some a) h₁ h₂ = h₁ a) ∧
        ModelOps.advanceEvaluation.match_1 motive none h₁ h₂ = h₂ none) ∧
    (∀ (motive : Option Evaluation → Sort u) (h₁ : (a : Evaluation) → motive (some a))
        (h₂ : (x : Option Evaluation) → motive x),
      (∀ a, ModelOps.advanceEvaluation.match_9 motive (some a) h₁ h₂ = h₁ a) ∧
        ModelOps.advanceEvaluation.match_9 motive none h₁ h₂ = h₂ none) ∧
    (∀ (motive : Option ModelIO.Machine → Sort u) (h₁ : (a : ModelIO.Machine) → motive (some a))
        (h₂ : (x : Option ModelIO.Machine) → motive x),
      (∀ a, ModelOps.evaluationStart.match_1 motive (some a) h₁ h₂ = h₁ a) ∧
        ModelOps.evaluationStart.match_1 motive none h₁ h₂ = h₂ none) ∧
    (∀ (motive : Option DevConfig.Config → Sort u) (h₁ : (a : DevConfig.Config) → motive (some a))
        (h₂ : (x : Option DevConfig.Config) → motive x),
      (∀ a, ModelOps.evaluationStart.match_3 motive (some a) h₁ h₂ = h₁ a) ∧
        ModelOps.evaluationStart.match_3 motive none h₁ h₂ = h₂ none) ∧
    (∀ (motive : Option SealedRoot → Sort u) (h₁ : (a : SealedRoot) → motive (some a))
        (h₂ : (x : Option SealedRoot) → motive x),
      (∀ a, ModelOps.failedHeader.match_3 motive (some a) h₁ h₂ = h₁ a) ∧
        ModelOps.failedHeader.match_3 motive none h₁ h₂ = h₂ none) :=
  ⟨fun _ _ _ => ⟨fun _ => rfl, rfl⟩, fun _ _ _ => ⟨fun _ => rfl, rfl⟩,
    fun _ _ _ => ⟨fun _ => rfl, rfl⟩, fun _ _ _ => ⟨fun _ => rfl, rfl⟩,
    fun _ _ _ => ⟨fun _ => rfl, rfl⟩⟩

#print axioms inlineStop_eq
#print axioms pausedFrame_eq
#print axioms inlineObserve_eq
#print axioms observe_eq
#print axioms stopHeader_eq
#print axioms stoppedValue_eq
#print axioms renamed_matchers

end FvapiProof.Store.N26Sites
