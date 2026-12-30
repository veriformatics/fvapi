import Fvapi.Store.Allocation
import Fvapi.Store.Views
import Fvapi.Store.Seal
import FvapiProof.Store.Hist
import FvapiProof.Store.SurfacePrivate
import FvapiRef.Store.GraphChecks
import FvapiRef.Store.Seal

open private Fvapi.Store.refreshKind Fvapi.Store.refreshViews Fvapi.Store.finish
  from FvapiRef.Store.Seal

/-! Tier B C1: each order-sensitive or scalar history reader over `Hist` = its frozen chronological
`List` meaning (the lane-base body with every history read through `toList`), unconditional: no
`State.Valid`, uniqueness or order premise. -/
namespace FvapiProof.Store.TierB

open Fvapi.Store

/-- A decision instance means no more than its Prop: any two are equal (reversal route for every
changed `Decidable` instance whose Prop is unchanged or approved by its own row). -/
theorem decidable_unique {p : Prop} (a b : Decidable p) : a = b := Subsingleton.elim a b

/-! ## Nested attempts (C11) -/

theorem latestAttempt_listMeaning (xs : Hist Attempt) (number : Nat) :
    latestAttempt xs number = xs.toList.reverse.find? (fun a => a.number == number) := by
  simp [latestAttempt]

private theorem max_fold_order (xs : List Nat) (n : Nat) :
    xs.foldl max n = max n (xs.foldl max 0) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (max n x), ih (max 0 x)]
    omega

private theorem max_fold_reverse (xs : List Nat) (n : Nat) :
    xs.reverse.foldl max n = xs.foldl max n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rw [max_fold_order xs n, max_fold_order xs (max n x)]
    omega

theorem attemptCount_listMeaning (xs : Hist Attempt) :
    attemptCount xs = (xs.toList.map Attempt.number).foldl max 0 := by
  rw [FvapiProof.Store.Hist.toList_def, List.map_reverse, max_fold_reverse, List.foldl_map]
  rfl

theorem eventsExact_listMeaning (xs : Hist Attempt) :
    EventsExact xs ↔ xs.toList.map Attempt.event = List.range' 1 xs.toList.length := by
  simp only [EventsExact, FvapiProof.Store.Hist.length_eq]

/-! The frozen List meanings (lane base 349a2e8 `Fvapi/Store/Model.lean:207–217, 226–236`)
verbatim, the row's attempts read through `toList` (M4 §3 N2s roots). -/
namespace ListMeaning

def latestAttempt (xs : List Attempt) (number : Nat) : Option Attempt :=
  xs.reverse.find? (fun a => a.number == number)

def attemptCount (xs : List Attempt) : Nat := (xs.map Attempt.number).foldl max 0

def AttemptEvolution (past : List Attempt) (next : Attempt) : Prop := next.Shape ∧
  next.event = past.length + 1 ∧
  (match latestAttempt past next.number with
   | none => next.number = attemptCount past + 1 ∧ next.version = 1
   | some previous => next.version = previous.version + 1 ∧
       next.claimed = previous.claimed ∧ next.expires = previous.expires)

def Row.Shape (r : Row) : Prop :=
  r.caller = r.origin.caller ∧ r.id = r.origin.id ∧ Hex 32 r.id ∧
  0 < r.revision ∧ 0 < r.seq ∧ 0 < r.count ∧
  r.origin.created ≤ r.updated ∧ r.updated ≤ maxNumber ∧
  (r.entry.isSome = true ↔ r.state = .added) ∧
  (r.reason.isSome = true ↔ r.state = .declined) ∧
  (∀ s ∈ r.reason, Between 1 4096 s) ∧
  (r.origin.kind = .request → r.count = 1 ∧ r.resolved = none) ∧
  (∀ a ∈ r.attempts.toList, a.Shape) ∧
  (r.attempts.toList.map Attempt.event = List.range' 1 r.attempts.toList.length)

end ListMeaning

theorem attemptEvolution_listMeaning (past : Hist Attempt) (next : Attempt) :
    AttemptEvolution past next ↔ ListMeaning.AttemptEvolution past.toList next := by
  simp only [AttemptEvolution, ListMeaning.AttemptEvolution, latestAttempt_listMeaning,
    attemptCount_listMeaning, ListMeaning.latestAttempt, ListMeaning.attemptCount,
    FvapiProof.Store.Hist.length_eq]
  exact Iff.rfl

theorem rowShape_listMeaning (r : Row) : r.Shape ↔ ListMeaning.Row.Shape r := by
  simp only [Row.Shape, ListMeaning.Row.Shape, eventsExact_listMeaning,
    FvapiProof.Store.Hist.mem_toList]

/-! ## Rows -/

theorem latestRow_listMeaning (s : State) (caller id : String) :
    latestRow s caller id =
      s.revisions.toList.reverse.find? (fun r => r.caller == caller && r.id == id) := by
  simp [latestRow]

private theorem rowScan_eq (r : Row) (xs : List Row) :
    rowIsCurrentScan r xs =
      ((xs.find? (fun x => x.caller == r.caller && x.id == r.id)).map
        (fun x => x.revision == r.revision)).getD false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (x.caller == r.caller && x.id == r.id) <;>
      simp [rowIsCurrentScan, List.find?, h, ih]

theorem rowIsCurrent_listMeaning (s : State) (r : Row) :
    rowIsCurrent s r = ((latestRow s r.caller r.id).map
      (fun x => x.revision == r.revision)).getD false := rowScan_eq r s.revisions.newest

theorem currentRows_listMeaning (s : State) :
    currentRows s = s.revisions.toList.filter (fun r =>
      ((latestRow s r.caller r.id).map (fun x => x.revision == r.revision)).getD false) := by
  simp only [currentRows, FvapiProof.Store.Hist.filter_eq]
  congr 1
  funext r
  exact rowIsCurrent_listMeaning s r

theorem idempotentOrigin_listMeaning (s : State) (caller key : String) :
    idempotentOrigin s caller key = s.origins.toList.find? (fun o =>
      o.caller == caller && o.kind == .request && o.idempotency == some key) := by
  simp only [idempotentOrigin, FvapiProof.Store.Hist.find?_eq]
  congr 1
  funext o
  cases o.idempotency <;> rfl

theorem coalescingRow_listMeaning (s : State) (caller : String) (keys : Keys) :
    coalescingRow s caller keys = (currentRows s).find? (fun r => r.caller == caller &&
      r.origin.kind == .miss && r.origin.keys == keys &&
      (r.state == .queued || r.state == .beingProved)) := by
  simp only [coalescingRow, FvapiProof.Store.Hist.find?_eq, currentRows_listMeaning,
    List.find?_filter]
  congr 1
  funext r
  rw [rowIsCurrent_listMeaning]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  simp only [and_comm, and_left_comm, and_assoc]

theorem currentRows_all_eq (s : State) (p : Row → Bool) :
    s.revisions.all (fun r => if !(rowIsCurrent s r) then true else p r) =
      (currentRows s).all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [FvapiProof.Store.Hist.all_eq, List.all_eq_true, currentRows_listMeaning,
    List.mem_filter]
  constructor
  · intro h r hr
    have good := h r hr.1
    have cur : rowIsCurrent s r = true := by simpa only [rowIsCurrent_listMeaning] using hr.2
    simpa only [cur, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using good
  · intro h r hr
    cases current : rowIsCurrent s r
    · simp
    · have good := h r ⟨hr, by simpa only [← rowIsCurrent_listMeaning] using current⟩
      simpa only [current, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using good

/-! ## Entries, ids, allocation -/

theorem entryAt_listMeaning (s : State) (e : EntryId) :
    entryAt s e = s.entries.toList.find? (fun x => x.identity == e) := by
  simp [entryAt]

private theorem revision_fold (id : String) (xs : List Entry) (n : Nat) :
    xs.foldl (fun n e => if e.identity.id == id then max n e.identity.revision else n) n =
      ((xs.filter (fun e => e.identity.id == id)).map (fun e => e.identity.revision)).foldl
        max n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases same : (x.identity.id == id) = true
    · simp only [same, ↓reduceIte, List.map_cons, List.foldl_cons]
      exact ih _
    · simp only [same, Bool.false_eq_true, ↓reduceIte]
      exact ih _

theorem latestEntryRevision_listMeaning (s : State) (id : String) :
    latestEntryRevision s id =
      ((s.entries.toList.filter (fun e => e.identity.id == id)).map
        (fun e => e.identity.revision)).foldl max 0 := by
  unfold latestEntryRevision
  rw [revision_fold, FvapiProof.Store.Hist.toList_def, List.filter_reverse, List.map_reverse,
    max_fold_reverse]

theorem allocatedHas_listMeaning (s : State) : allocatedHas s = (allocatedIds s).contains := by
  funext id
  apply Bool.eq_iff_iff.mpr
  simp only [allocatedHas, FvapiProof.Store.Hist.any_eq, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq, allocatedIds, rowIds, answerIds, FvapiProof.Store.Hist.map_eq,
    List.contains_iff_mem, List.mem_append, List.mem_map]

@[simp] theorem allocateHistory (s : State) (n : Nat) (tape : List Entropy) :
    allocateWith (allocatedHas s) n tape = allocate (allocatedIds s) n tape := by
  rw [allocatedHas_listMeaning]
  rfl

@[simp] theorem allocateHistory_row (s : State) (row : String) (n : Nat)
    (tape : List Entropy) :
    allocateWith (fun id => id == row || allocatedHas s id) n tape =
      allocate (row :: allocatedIds s) n tape := by
  rw [allocatedHas_listMeaning]
  unfold allocate
  apply congrArg (fun used => allocateWith used n tape)
  funext id
  simp only [List.contains_cons]

/-! ## Authority prefixes -/

private theorem foldl_add {α : Type} (f : α → Nat) (xs : List α) (n : Nat) :
    xs.foldl (fun acc x => acc + f x) n = n + (xs.map f).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, Nat.add_assoc]

theorem catalogAtPrefix_listMeaning (s : State) (operation : Nat) :
    catalogAtPrefix s operation =
      ((s.authority.toList.take operation).flatMap Event.roots).countP
        (fun ref => match ref with | .entry _ => true | _ => false) := by
  unfold catalogAtPrefix
  rw [foldl_add, Nat.zero_add, List.countP_flatMap, ← FvapiProof.Store.Hist.toList_keepPrefix,
    FvapiProof.Store.Hist.toList_def, List.map_reverse, List.sum_reverse]
  rfl

theorem generationBoundary_listMeaning (s : State) (generation : Nat) :
    generationBoundary s generation =
      (s.authority.toList.takeWhile (fun event => event.generation ≤ generation)).length :=
  FvapiProof.Store.Hist.prefixWhileLength_eq _ _

theorem prefixGeneration_listMeaning (s : State) (operation : Nat) :
    prefixGeneration s operation =
      (((s.authority.toList.take operation).getLast?).map Event.generation).getD 0 := by
  simp [prefixGeneration]

theorem selectedRoots_listMeaning (s : State) (covered : Nat) :
    selectedRoots s covered = (s.authority.toList.take covered).flatMap Event.roots := by
  simp [selectedRoots]

/-! ## Index view tails (K3, M4 T1)

`refreshViews` sizes only the batch's NEW authority events, once per seal, and adds them to each
kind's stored totals.
That is exact when the OLD views are exact for the previous state: the conditional refinement
below, per seal, under the candidate's event encoder (startup re-checks every stored view under the
opened store's encoder). -/

/-- A kind's stored tail = the exact uncovered authority suffix of `s` under `enc` (the first three
conjuncts of startup's view check, `Startup.lean:271–273`). -/
def TailExact (enc : Event → Fvapi.Json.Value) (s : State) (view : IndexView) : Prop :=
  view.covered ≤ s.counters.operation ∧ view.tailCount = s.counters.operation - view.covered ∧
    view.tailBytes = tailBytes enc (s.authority.toList.drop view.covered)

/-- The running totals = the full-tail recomputation over an exact old tail. -/
theorem runningTail_exact (encode : Event → Fvapi.Json.Value) (before fresh : List Event)
    (view : IndexView) (covered : view.covered ≤ before.length)
    (count : view.tailCount = (before.drop view.covered).length)
    (bytes : view.tailBytes = tailBytes encode (before.drop view.covered)) :
    runningTail view fresh.length (tailBytes encode fresh) =
      (((before ++ fresh).drop view.covered).length,
        tailBytes encode ((before ++ fresh).drop view.covered)) := by
  simp only [runningTail, count, bytes, List.drop_append_of_le_length covered, List.length_append,
    tailBytes, List.map_append, List.sum_append]

theorem IndexViews.get_set_self (views : IndexViews) (kind : IndexKind) (view : IndexView) :
    (views.set kind view).get kind = view := by
  cases kind <;> rfl

theorem IndexViews.get_set_ne (views : IndexViews) {kind other : IndexKind} (view : IndexView)
    (ne : other ≠ kind) : (views.set kind view).get other = views.get other := by
  cases kind <;> cases other <;> first | rfl | exact absurd rfl ne

theorem mem_indexKinds (kind : IndexKind) : kind ∈ indexKinds := by
  cases kind <;> simp [indexKinds]

theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (ran : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases ran
  | ok a => exact ⟨a, rfl, ran⟩

theorem map_eq_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β}
    (ran : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases ran
  | ok a => exact ⟨a, rfl, Except.ok.inj ran⟩

/-- One kind: an exact OLD tail for `before` stays exact for `state` = `before` + `fresh`, within
the limits (a checkpoint resets it to the empty tail). -/
theorem refreshKind_exact {founder : String} {hash : Hash} {limits : Limits}
    {before state : State} {authority : Head} {data data' : CandidateData} {kind : IndexKind}
    {view result : IndexView} {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    (exact : TailExact enc before view)
    (length : before.authority.toList.length = before.counters.operation)
    (extend : state.authority.toList = before.authority.toList ++ fresh)
    (counted : state.counters.operation = before.counters.operation + fresh.length)
    (ran : Fvapi.Store.refreshKind founder hash limits state authority data kind view fresh.length
      (tailBytes enc fresh) = .ok (data', result)) :
    TailExact enc state result ∧ result.tailCount ≤ limits.tailOperations ∧
      result.tailBytes ≤ limits.tailBytes := by
  obtain ⟨le, count, bytes⟩ := exact
  have covered : view.covered ≤ before.authority.toList.length := by omega
  have total := runningTail_exact enc before.authority.toList fresh view covered
    (by rw [List.length_drop, length, count]) bytes
  have size : state.authority.toList.length = state.counters.operation := by
    rw [extend, List.length_append, length, counted]
  unfold Fvapi.Store.refreshKind at ran
  split at ran
  next => cases ran
  next =>
    dsimp only at ran
    split at ran
    next =>
      obtain ⟨built, -, same⟩ := map_eq_ok ran
      cases same
      refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
      unfold TailExact
      dsimp only
      refine ⟨Nat.le_refl _, (Nat.sub_self _).symm, ?_⟩
      rw [List.drop_of_length_le (Nat.le_of_eq size)]
      rfl
    next within =>
      cases ran
      rw [total] at within ⊢
      rw [← extend] at within ⊢
      unfold TailExact
      dsimp only at within ⊢
      refine ⟨⟨by omega, by rw [List.length_drop, size], rfl⟩, by omega, by omega⟩

/-- A fold that sets each listed kind from `step`: a listed kind ends with a view `step` produced,
an unlisted kind keeps its initial view. -/
theorem foldlM_set {step : CandidateData → IndexKind → Except ReadError (CandidateData × IndexView)}
    {P : IndexKind → IndexView → Prop}
    (sound : ∀ data kind data' view, step data kind = .ok (data', view) → P kind view) :
    ∀ (kinds : List IndexKind) (acc result : CandidateData × IndexViews),
      kinds.foldlM (fun acc kind =>
        (step acc.1 kind).map fun next => (next.1, acc.2.set kind next.2)) acc = .ok result →
      ∀ kind, P kind (result.2.get kind) ∨ (kind ∉ kinds ∧ result.2.get kind = acc.2.get kind)
  | [], acc, result, ran, kind => by
    simp only [List.foldlM_nil] at ran
    cases ran
    exact .inr ⟨List.not_mem_nil, rfl⟩
  | k :: rest, acc, result, ran, kind => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨acc', first, ran⟩ := bind_eq_ok ran
    obtain ⟨⟨data', view⟩, stepped, same⟩ := map_eq_ok first
    cases same
    have here := sound _ _ _ _ stepped
    rcases foldlM_set sound rest _ result ran kind with done | ⟨absent, kept⟩
    · exact .inl done
    · by_cases eq : kind = k
      · subst eq
        refine .inl ?_
        rw [kept]
        dsimp only
        rw [IndexViews.get_set_self]
        exact here
      · refine .inr ⟨fun inside => (List.mem_cons.mp inside).elim eq absent, ?_⟩
        rw [kept]
        dsimp only
        exact IndexViews.get_set_ne _ _ eq

/-- `refreshViews`, written out per kind so its compiled symbol survives (the M4 T1 region) =
the `indexKinds` fold of `refreshKind` over the NEW events, sized once. -/
theorem refreshViews_fold (founder : String) (hash : Hash) (limits : Limits) (state : State)
    (authority : Head) (initial : CandidateData) (old : IndexViews)
    (enc : Event → Fvapi.Json.Value) (fresh : List Event) :
    Fvapi.Store.refreshViews founder hash limits state authority initial old enc fresh =
      indexKinds.foldlM (init := (initial, old)) fun acc kind =>
        (Fvapi.Store.refreshKind founder hash limits state authority acc.1 kind (old.get kind)
          fresh.length (tailBytes enc fresh)).map fun next => (next.1, acc.2.set kind next.2) := by
  unfold Fvapi.Store.refreshViews
  simp only [indexKinds, List.foldlM_cons, List.foldlM_nil, bind_pure]

/-- `refreshViews_preserves`: every kind's refreshed view is exact for `state` and within the
limits whenever every OLD view is exact for `before` and `state` = `before` + `fresh`. -/
theorem refreshViews_preserves {founder : String} {hash : Hash} {limits : Limits}
    {before state : State} {authority : Head} {initial data : CandidateData}
    {old views : IndexViews} {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    (exact : ∀ kind, TailExact enc before (old.get kind))
    (length : before.authority.toList.length = before.counters.operation)
    (extend : state.authority.toList = before.authority.toList ++ fresh)
    (counted : state.counters.operation = before.counters.operation + fresh.length)
    (ran : Fvapi.Store.refreshViews founder hash limits state authority initial old enc fresh =
      .ok (data, views)) (kind : IndexKind) :
    TailExact enc state (views.get kind) ∧ (views.get kind).tailCount ≤ limits.tailOperations ∧
      (views.get kind).tailBytes ≤ limits.tailBytes := by
  rw [refreshViews_fold] at ran
  rcases foldlM_set (P := fun _ view => TailExact enc state view ∧
      view.tailCount ≤ limits.tailOperations ∧ view.tailBytes ≤ limits.tailBytes)
    (step := fun d k => Fvapi.Store.refreshKind founder hash limits state authority d k (old.get k)
      fresh.length (tailBytes enc fresh))
    (fun _ k _ _ stepped => refreshKind_exact (exact k) length extend counted stepped)
    indexKinds _ _ ran kind with done | ⟨absent, -⟩
  · exact done
  · exact absurd (mem_indexKinds kind) absent

theorem finish_ok {founder : String} {hash : Hash} {state : State} {data : CandidateData}
    {layout : RootLayout} {previous : Option AnyRecordRef} {now : Nat} {root : SealedRoot}
    (ran : Fvapi.Store.finish founder hash state data layout previous now = .ok root) :
    root.state = state ∧ root.layout = layout := by
  unfold Fvapi.Store.finish at ran
  by_cases same : founder = state.founder
  · subst same
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at ran
    obtain ⟨⟨data, reference⟩, -, ran⟩ := bind_eq_ok ran
    dsimp only at ran
    obtain ⟨_, -, ran⟩ := bind_eq_ok ran
    cases ran
    exact ⟨rfl, rfl⟩
  · simp only [ne_eq, same, not_false_eq_true, ↓reduceIte] at ran
    cases ran

/-- `viewsTailExact` (M4 T1): a sealed root's every index view is exact for the sealed state and
within the limits, when the previous root's views are exact for its state under the candidate's
event encoder and the batch only appends authority events. Encoder agreement between this
candidate, the next one and the reopened store is outside this statement. -/
theorem viewsTailExact {founder : String} {hash : Hash} {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (exact : ∀ kind, TailExact (eventValue candidate.address) before.state
      (before.layout.views.get kind))
    (length : before.state.authority.toList.length = before.state.counters.operation)
    (grown : before.state.authority.toList <+: state.authority.toList)
    (counted : state.counters.operation = state.authority.toList.length)
    (ran : sealBatch founder hash limits before state candidate now = .ok root) (kind : IndexKind) :
    TailExact (eventValue candidate.address) root.state (root.layout.views.get kind) ∧
      (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
      (root.layout.views.get kind).tailBytes ≤ limits.tailBytes := by
  have extend : state.authority.toList = before.state.authority.toList ++
      state.authority.drop before.state.authority.length := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq]
    exact (List.prefix_iff_eq_append.mp grown).symm
  have grew : state.counters.operation = before.state.counters.operation +
      (state.authority.drop before.state.authority.length).length := by
    have shorter := grown.length_le
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, List.length_drop]
    omega
  unfold sealBatch at ran
  dsimp only at ran
  obtain ⟨⟨data, authority⟩, -, ran⟩ := bind_eq_ok ran
  obtain ⟨⟨data, requests⟩, -, ran⟩ := bind_eq_ok ran
  obtain ⟨⟨data, answers⟩, -, ran⟩ := bind_eq_ok ran
  obtain ⟨⟨data, changes⟩, -, ran⟩ := bind_eq_ok ran
  obtain ⟨⟨data, views⟩, refreshed, ran⟩ := bind_eq_ok ran
  obtain ⟨rootState, rootLayout⟩ := finish_ok ran
  rw [rootState, rootLayout]
  exact refreshViews_preserves exact length extend grew refreshed kind

/-- `viewsTailExact` for the memo-threaded seal the dev runtime runs (`sealBatchMemo_fst`). -/
theorem viewsTailExact_memo {founder : String} {hash : Hash} {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {memo memo' : DecodeMemo hash}
    (exact : ∀ kind, TailExact (eventValue candidate.address) before.state
      (before.layout.views.get kind))
    (length : before.state.authority.toList.length = before.state.counters.operation)
    (grown : before.state.authority.toList <+: state.authority.toList)
    (counted : state.counters.operation = state.authority.toList.length)
    (ran : sealBatchMemo founder hash limits before state candidate now memo = .ok (root, memo'))
    (kind : IndexKind) :
    TailExact (eventValue candidate.address) root.state (root.layout.views.get kind) ∧
      (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
      (root.layout.views.get kind).tailBytes ≤ limits.tailBytes := by
  have fst := sealBatchMemo_fst founder hash limits before state candidate now memo
  rw [ran] at fst
  exact viewsTailExact exact length grown counted fst.symm kind

/-- Startup's view check (`Startup.lean:271–274`) holds for a view the seal certified: its five
conjuncts, read over `Hist.drop` as startup reads them. -/
theorem startupGuard {enc : Event → Fvapi.Json.Value} {s : State} {view : IndexView}
    {limits : Limits}
    (certified : TailExact enc s view ∧ view.tailCount ≤ limits.tailOperations ∧
      view.tailBytes ≤ limits.tailBytes) :
    view.covered ≤ s.counters.operation ∧ view.tailCount = s.counters.operation - view.covered ∧
      view.tailBytes = tailBytes enc (s.authority.drop view.covered) ∧
      view.tailCount ≤ limits.tailOperations ∧ view.tailBytes ≤ limits.tailBytes := by
  obtain ⟨⟨le, count, bytes⟩, countLe, bytesLe⟩ := certified
  exact ⟨le, count, by rw [FvapiProof.Store.Hist.drop_eq]; exact bytes, countLe, bytesLe⟩

/-- M4 T1-err: a kind whose OLD view covers past the operation counter fails the refresh with
`.corrupt .graph`, before its running total or any checkpoint. -/
theorem refreshKind_guard {founder : String} {hash : Hash} {limits : Limits} {state : State}
    {authority : Head} {data : CandidateData} {kind : IndexKind} {view : IndexView}
    {freshCount freshBytes : Nat} (past : state.counters.operation < view.covered) :
    Fvapi.Store.refreshKind founder hash limits state authority data kind view freshCount
      freshBytes = .error (.corrupt .graph) := by
  unfold Fvapi.Store.refreshKind
  simp only [past, ↓reduceIte]

/-- The first index kind (`entries`, T1-err's tampered view) past the counter ⇒ the whole refresh
fails `.corrupt .graph`. -/
theorem refreshViews_guard {founder : String} {hash : Hash} {limits : Limits} {state : State}
    {authority : Head} {initial : CandidateData} {old : IndexViews}
    {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    (past : state.counters.operation < (old.get .entries).covered) :
    Fvapi.Store.refreshViews founder hash limits state authority initial old enc fresh =
      .error (.corrupt .graph) := by
  rw [refreshViews_fold]
  simp only [indexKinds, List.foldlM_cons, refreshKind_guard past]
  rfl

/-! ## Delivery events (M4 T3) -/

/-- The compiled delivery check (`deliveryEventsExactFast`, `deliveryEventsExact`'s `@[csimp]`
twin: root membership in place, no ref per pair) = the reviewed check on every state + address
map, empty and nonempty delivery histories alike. -/
theorem deliveryEventsExactFast_eq (state : State) (address : AddressMap) :
    deliveryEventsExactFast state address = deliveryEventsExact state address := by
  rw [deliveryEventsExact_eq_fast]

end FvapiProof.Store.TierB
