import FvapiProof.Store.A3Monotone
import FvapiProof.Store.A4Overflow
import FvapiProof.Store.A2Points
import Fvapi.Store.A3Overlay

open private Fvapi.Store.finishLive from Fvapi.Store.Seal

/-! Store walks SW-A7: a root's attempt facts (`PointSidecars.facts`) are exact for its state —
each (caller, id)'s entry = the facts of its current revision's attempts (newest event per number,
maximum number, event count; absent = empty) — empty at genesis, built from each row's latest
revision on both startup routes (no validity premise), extended by the NEW revisions (the
overlay + the shipped seal `sealBatchPoints`) under `State.Valid`'s per-row attempt prefix chain;
then the switched decisions = the frozen ones on `OracleAgrees`' domain: `attemptAppendA7` from
exact facts, `updateShapeA7` / `admitShapeA7` from the old row's own validity. -/
namespace FvapiProof.Store.A7Facts

open Fvapi.Store

/-! ### One row's facts -/

/-- The maximum attempt number of a chronological list (`attemptCount`'s fold, oldest first). -/
def maxOf (xs : List Attempt) : Nat := xs.foldl (fun m a => Max.max m a.number) 0

/-- `f` = the facts of the chronological attempts `xs`. -/
structure RowFacts (f : RowAttempts) (xs : List Attempt) : Prop where
  latest : ∀ n, f.latest.get? n = xs.reverse.find? (·.number == n)
  max : f.max = maxOf xs
  events : f.events = xs.length

theorem foldl_max (xs : List Attempt) (init : Nat) :
    xs.foldl (fun m a => Max.max m a.number) init = Max.max init (maxOf xs) := by
  induction xs generalizing init with
  | nil => simp [maxOf]
  | cons a xs ih =>
    simp only [maxOf, List.foldl_cons] at ih ⊢
    rw [ih, ih (Max.max 0 a.number), Nat.zero_max, Nat.max_assoc]

theorem maxOf_append (xs : List Attempt) (a : Attempt) :
    maxOf (xs ++ [a]) = Max.max (maxOf xs) a.number := by
  simp [maxOf, List.foldl_append]

theorem maxOf_reverse (xs : List Attempt) : maxOf xs.reverse = maxOf xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, maxOf_append, ih]
    show Max.max (maxOf xs) a.number = xs.foldl (fun m a => Max.max m a.number) (Max.max 0 a.number)
    rw [foldl_max xs (Max.max 0 a.number), Nat.zero_max]
    exact Nat.max_comm _ _

/-- `attemptCount` = the chronological maximum. -/
theorem attemptCount_eq (h : Hist Attempt) : attemptCount h = maxOf h.toList := by
  rw [← maxOf_reverse, FvapiProof.Store.Hist.toList_def, List.reverse_reverse]
  rfl

/-- `latestAttempt` = the newest matching event. -/
theorem latestAttempt_eq (h : Hist Attempt) (n : Nat) :
    latestAttempt h n = h.toList.reverse.find? (·.number == n) := by
  simp [latestAttempt]

theorem rowFacts_empty : RowFacts {} [] :=
  ⟨fun n => by simp [Std.TreeMap.get?_eq_getElem?], rfl, rfl⟩

theorem rowFacts_push {f : RowAttempts} {xs : List Attempt} (exact : RowFacts f xs)
    (a : Attempt) : RowFacts (f.push a) (xs ++ [a]) := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · simp only [RowAttempts.push, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.find?_cons]
    by_cases same : a.number = n
    · simp [same]
    · have ne : (a.number == n) = false := by simp [same]
      have cmp : (compare a.number n = .eq) = False := by
        simp [same]
      simp only [cmp, ↓reduceIte, ne]
      rw [← Std.TreeMap.get?_eq_getElem?, exact.latest n]
  · simp [RowAttempts.push, exact.max, maxOf_append]
  · simp [RowAttempts.push, exact.events]

theorem rowFacts_fold : ∀ (ys : List Attempt) {f : RowAttempts} {xs : List Attempt},
    RowFacts f xs → RowFacts (ys.foldl RowAttempts.push f) (xs ++ ys)
  | [], _, _, exact => by simpa using exact
  | y :: ys, _, _, exact => by
    rw [List.foldl_cons]
    have step := rowFacts_fold ys (rowFacts_push exact y)
    simpa [List.append_assoc] using step

/-- Every attempt of `xs`, from no facts. -/
theorem rowFacts_full (xs : List Attempt) : RowFacts (xs.foldl RowAttempts.push {}) xs := by
  simpa using rowFacts_fold xs rowFacts_empty

/-! ### Every row's facts -/

def rowKey (caller id : String) (r : Row) : Bool := r.caller == caller && r.id == id

theorem rowKey_iff {caller id : String} {r : Row} :
    rowKey caller id r = true ↔ r.caller = caller ∧ r.id = id := by
  simp [rowKey]

/-- The attempts of the newest revision of (caller, id) in a chronological revision list. -/
noncomputable def attemptsOf (revisions : List Row) (caller id : String) : List Attempt :=
  ((revisions.reverse.find? (rowKey caller id)).map (·.attempts.toList)).getD []

/-- Facts exact for a chronological revision list. -/
def ExactL (facts : AttemptFacts) (revisions : List Row) : Prop :=
  ∀ caller id, RowFacts (facts.get caller id) (attemptsOf revisions caller id)

/-- Facts exact for a state: each (caller, id)'s entry = the facts of its current revision's
attempts (`latestRow`; no revision = empty). -/
def FactsExact (facts : AttemptFacts) (state : State) : Prop :=
  ExactL facts state.revisions.toList

theorem attemptsOf_latest {state : State} {caller id : String} {old : Row}
    (found : latestRow state caller id = some old) :
    attemptsOf state.revisions.toList caller id = old.attempts.toList := by
  simp only [latestRow, FvapiProof.Store.Hist.findNewest?_eq] at found
  have same : (fun r : Row => r.caller == caller && r.id == id) = rowKey caller id := rfl
  rw [same] at found
  simp [attemptsOf, found]

theorem key_of_latest {state : State} {caller id : String} {old : Row}
    (found : latestRow state caller id = some old) : old.caller = caller ∧ old.id = id := by
  simp only [latestRow, FvapiProof.Store.Hist.findNewest?_eq] at found
  have hit := List.find?_some found
  simpa using hit

theorem get_insert (facts : AttemptFacts) (key : String × String) (v : RowAttempts)
    (caller id : String) :
    AttemptFacts.get (facts.insert key v) caller id =
      if key = (caller, id) then v else facts.get caller id := by
  simp only [AttemptFacts.get, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    FvapiProof.Store.N6Index.rowCompare_eq]
  by_cases same : key = (caller, id) <;> simp [same]

theorem attemptsOf_push (revisions : List Row) (r : Row) (caller id : String) :
    attemptsOf (revisions ++ [r]) caller id =
      if (r.caller, r.id) = (caller, id) then r.attempts.toList
      else attemptsOf revisions caller id := by
  by_cases same : (r.caller, r.id) = (caller, id)
  · have hit : rowKey caller id r = true := by
      simp only [Prod.mk.injEq] at same
      exact rowKey_iff.mpr same
    simp [attemptsOf, hit, same]
  · have miss : rowKey caller id r = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      exact same (by rw [(rowKey_iff.mp hit).1, (rowKey_iff.mp hit).2])
    simp [attemptsOf, miss, same]

/-- One NEW revision whose attempts extend its row's current ones. -/
theorem exactL_push {facts : AttemptFacts} {revisions : List Row} (exact : ExactL facts revisions)
    (r : Row) (grown : attemptsOf revisions r.caller r.id <+: r.attempts.toList) :
    ExactL (facts.push r) (revisions ++ [r]) := by
  obtain ⟨suffix, same⟩ := grown
  have here := exact r.caller r.id
  intro caller id
  rw [attemptsOf_push]
  unfold AttemptFacts.push
  dsimp only
  by_cases fresh : (facts.get r.caller r.id).events < r.attempts.length
  · simp only [fresh, ↓reduceIte, get_insert]
    by_cases key : (r.caller, r.id) = (caller, id)
    · simp only [key, ↓reduceIte]
      simp only [Prod.mk.injEq] at key
      obtain ⟨rfl, rfl⟩ := key
      have dropped : r.attempts.drop (facts.get r.caller r.id).events = suffix := by
        rw [FvapiProof.Store.Hist.drop_eq, here.events, ← same, List.drop_left]
      rw [dropped, ← same]
      exact rowFacts_fold suffix here
    · simp only [key, ↓reduceIte]
      exact exact caller id
  · simp only [fresh, ↓reduceIte]
    by_cases key : (r.caller, r.id) = (caller, id)
    · simp only [key, ↓reduceIte]
      simp only [Prod.mk.injEq] at key
      obtain ⟨rfl, rfl⟩ := key
      have lengths := congrArg List.length same
      rw [List.length_append] at lengths
      have stale : ¬ (attemptsOf revisions r.caller r.id).length < r.attempts.toList.length := by
        rw [← here.events, ← FvapiProof.Store.Hist.length_eq]
        exact fresh
      have none : suffix = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [← same, none, List.append_nil]
      exact here
    · simp only [key, ↓reduceIte]
      exact exact caller id

/-- Chronological NEW revisions over a pairwise per-row attempt prefix chain. -/
theorem exactL_extend : ∀ (fresh : List Row) {facts : AttemptFacts} {revisions : List Row},
    ExactL facts revisions →
    (revisions ++ fresh).Pairwise (fun a b => a.caller = b.caller → a.id = b.id →
      a.attempts.toList <+: b.attempts.toList) →
    ExactL (facts.extend fresh) (revisions ++ fresh)
  | [], _, _, exact, _ => by simpa [AttemptFacts.extend] using exact
  | r :: rest, _, revisions, exact, chain => by
    have grown : attemptsOf revisions r.caller r.id <+: r.attempts.toList := by
      unfold attemptsOf
      cases found : revisions.reverse.find? (rowKey r.caller r.id) with
      | none => exact List.nil_prefix
      | some p =>
        have member : p ∈ revisions := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
        have hit := rowKey_iff.mp (List.find?_some found)
        exact (List.pairwise_append.mp chain).2.2 p member r (List.mem_cons_self ..) hit.1 hit.2
    have step := exactL_push exact r grown
    have chain' : ((revisions ++ [r]) ++ rest).Pairwise (fun a b => a.caller = b.caller →
        a.id = b.id → a.attempts.toList <+: b.attempts.toList) := by
      simpa [List.append_assoc] using chain
    have ih := exactL_extend rest step chain'
    simpa [AttemptFacts.extend, List.foldl_cons, List.append_assoc] using ih

/-! ### The prefix chain from `State.Valid` -/

/-- An earlier revision's attempts are a prefix of a later one's, along a row's revisions (spec
`State.Valid`: revisions numbered 1…n chronologically + the evolution clause; A3Monotone's
`attempts_mono` argument, its prefix itself kept). -/
theorem attempts_prefix {state : State} (valid : (FvapiSpec.StoreModel.toState state).Valid) :
    state.revisions.toList.Pairwise fun a b => a.caller = b.caller → a.id = b.id →
      a.attempts.toList <+: b.attempts.toList := by
  have parts := valid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, originFacts, rows, evolution, _⟩ := parts
  rw [List.pairwise_iff_forall_sublist]
  intro a b sub sameCaller sameId
  have memA := FvapiProof.Store.A3Monotone.toRow_mem (sub.subset (List.mem_cons_self ..))
  have memB := FvapiProof.Store.A3Monotone.toRow_mem
    (sub.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have shape := (rows _ memA).1.1
  have numbered := ((originFacts _ (rows _ memA).2.1).2.2.2)
  have mapped : List.Sublist [FvapiSpec.StoreModel.toRow a, FvapiSpec.StoreModel.toRow b]
      (FvapiSpec.StoreModel.toState state).revisions := by
    simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq]
    exact sub.map FvapiSpec.StoreModel.toRow
  have filtered := mapped.filter fun r =>
    r.caller == (FvapiSpec.StoreModel.toRow a).origin.caller &&
      r.id == (FvapiSpec.StoreModel.toRow a).origin.id
  have keepA : ((FvapiSpec.StoreModel.toRow a).caller ==
      (FvapiSpec.StoreModel.toRow a).origin.caller &&
      (FvapiSpec.StoreModel.toRow a).id == (FvapiSpec.StoreModel.toRow a).origin.id) = true := by
    simp [shape.1, shape.2.1]
  have keepB : ((FvapiSpec.StoreModel.toRow b).caller ==
      (FvapiSpec.StoreModel.toRow a).origin.caller &&
      (FvapiSpec.StoreModel.toRow b).id == (FvapiSpec.StoreModel.toRow a).origin.id) = true := by
    have callerB : (FvapiSpec.StoreModel.toRow b).caller =
        (FvapiSpec.StoreModel.toRow a).caller := sameCaller.symm
    have idB : (FvapiSpec.StoreModel.toRow b).id = (FvapiSpec.StoreModel.toRow a).id :=
      sameId.symm
    simp [callerB, idB, shape.1, shape.2.1]
  simp only [List.filter_cons, keepA, keepB, ↓reduceIte, List.filter_nil] at filtered
  have increasing := List.pairwise_lt_range' (s := 1)
    (n := ((FvapiSpec.StoreModel.toState state).revisions.filter fun r =>
      r.caller == (FvapiSpec.StoreModel.toRow a).origin.caller &&
        r.id == (FvapiSpec.StoreModel.toRow a).origin.id).length)
  rw [← numbered, List.pairwise_map] at increasing
  have lt := List.pairwise_pair.1 (increasing.sublist filtered)
  have older := (evolution _ memA _ memB sameCaller sameId lt).2.1
  simp only [FvapiSpec.StoreModel.toRow, FvapiSpec.StoreModel.chron] at older
  have back := older.map FvapiSpec.StoreModel.fromAttempt
  simpa [List.map_map, Function.comp_def, FvapiProof.Store.Hist.toList_def] using back

/-! ### Producers -/

theorem factsExact_empty {state : State} (empty : state.revisions.toList = []) :
    FactsExact {} state := by
  intro caller id
  have none : attemptsOf state.revisions.toList caller id = [] := by simp [attemptsOf, empty]
  rw [none]
  simpa [AttemptFacts.get, Std.TreeMap.get?_eq_getElem?] using rowFacts_empty

/-- Seal adoption + the overlay: the facts extended by the NEW revisions of a valid state whose
revisions extend `base`'s are exact for it. -/
theorem factsExact_extend {facts : AttemptFacts} {base state : State}
    (exact : FactsExact facts base) (grown : base.revisions.toList <+: state.revisions.toList)
    (valid : (FvapiSpec.StoreModel.toState state).Valid) :
    FactsExact (facts.extend (state.revisions.drop base.revisions.length)) state := by
  obtain ⟨fresh, same⟩ := grown
  have dropped : state.revisions.drop base.revisions.length = fresh := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← same]
    simp
  have chain := attempts_prefix valid
  rw [← same] at chain
  unfold FactsExact
  rw [dropped, ← same]
  exact exactL_extend fresh exact chain

/-! ### Startup: each row's latest revision -/

theorem keys_insert (keys : RowKeys) (k k' : String × String) :
    (keys.insert k).contains k' = (Decidable.decide (k = k') || keys.contains k') := by
  rw [Std.TreeSet.contains_insert]
  by_cases same : k = k'
  · simp [same]
  · have ne : rowCompare k k' ≠ .eq := fun h => same (FvapiProof.Store.N6Index.rowCompare_eq.mp h)
    simp [ne, same]

theorem facts_get?_insert (facts : AttemptFacts) (k k' : String × String) (v : RowAttempts) :
    (facts.insert k v).get? k' = if k = k' then some v else facts.get? k' := by
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    FvapiProof.Store.N6Index.rowCompare_eq]

/-- The entry startup records for a key's latest revision `r`. -/
def startEntry (r : Row) : Option RowAttempts :=
  if r.attempts.isEmpty then none else some ((r.attempts.drop 0).foldl RowAttempts.push {})

/-- The startup fold after a newest-first prefix `done` of the spine: the keys met = `done`'s, each
met key's entry = its first (newest) revision's, every other key none. -/
def StartInv (done : List Row) (acc : AttemptFacts × RowKeys) : Prop :=
  (∀ caller id, acc.2.contains (caller, id) = done.any (rowKey caller id)) ∧
  ∀ caller id, acc.1.get? (caller, id) = (done.find? (rowKey caller id)).bind startEntry

theorem startInv_step {done : List Row} {acc : AttemptFacts × RowKeys}
    (inv : StartInv done acc) (r : Row) :
    StartInv (done ++ [r]) (AttemptFacts.startStep acc r) := by
  obtain ⟨met, entries⟩ := inv
  have self : rowKey r.caller r.id r = true := rowKey_iff.mpr ⟨rfl, rfl⟩
  unfold AttemptFacts.startStep
  dsimp only
  by_cases seen : acc.2.contains (r.caller, r.id) = true
  · simp only [seen, ↓reduceIte]
    have before : done.any (rowKey r.caller r.id) = true := by rw [← met]; exact seen
    obtain ⟨p, pm, pk⟩ := List.any_eq_true.mp before
    have pkey := rowKey_iff.mp pk
    refine ⟨fun caller id => ?_, fun caller id => ?_⟩
    · rw [met, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      by_cases key : rowKey caller id r = true
      · obtain ⟨rfl, rfl⟩ := rowKey_iff.mp key
        rw [key, before]
        rfl
      · rw [Bool.eq_false_iff.mpr key, Bool.or_false]
    · rw [entries, List.find?_append]
      cases found : done.find? (rowKey caller id) with
      | some q => rfl
      | none =>
        by_cases key : rowKey caller id r = true
        · obtain ⟨rfl, rfl⟩ := rowKey_iff.mp key
          exact absurd pk (List.find?_eq_none.mp found p pm)
        · simp [key]
  · simp only [seen, Bool.false_eq_true, ↓reduceIte]
    have before : done.any (rowKey r.caller r.id) = false := by
      rw [← met]
      exact Bool.eq_false_iff.mpr seen
    have absent : done.find? (rowKey r.caller r.id) = none :=
      List.find?_eq_none.mpr fun x xm hit => List.any_eq_false.mp before x xm hit
    refine ⟨fun caller id => ?_, fun caller id => ?_⟩
    · rw [keys_insert, met, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      by_cases key : (r.caller, r.id) = (caller, id)
      · simp only [Prod.mk.injEq] at key
        obtain ⟨rfl, rfl⟩ := key
        simp [self]
      · have miss : rowKey caller id r = false := by
          apply Bool.eq_false_iff.mpr
          intro hit
          obtain ⟨hc, hi⟩ := rowKey_iff.mp hit
          exact key (by rw [hc, hi])
        simp [key, miss, Bool.or_comm]
    · rw [List.find?_append]
      by_cases key : (r.caller, r.id) = (caller, id)
      · simp only [Prod.mk.injEq] at key
        obtain ⟨rfl, rfl⟩ := key
        rw [absent]
        simp only [Option.none_or, List.find?_cons, self, Option.bind_some]
        unfold startEntry
        cases e : r.attempts.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [facts_get?_insert]
          simp
        · simp only [↓reduceIte]
          rw [entries, absent]
          rfl
      · have miss : rowKey caller id r = false := by
          apply Bool.eq_false_iff.mpr
          intro hit
          obtain ⟨hc, hi⟩ := rowKey_iff.mp hit
          exact key (by rw [hc, hi])
        simp only [List.find?_cons, miss, List.find?_nil, Option.or_none]
        cases e : r.attempts.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [facts_get?_insert]
          simp only [key, ↓reduceIte]
          exact entries caller id
        · simp only [↓reduceIte]
          exact entries caller id

theorem startInv_fold : ∀ (rest : List Row) {done : List Row} {acc : AttemptFacts × RowKeys},
    StartInv done acc → StartInv (done ++ rest) (rest.foldl AttemptFacts.startStep acc)
  | [], _, _, inv => by simpa using inv
  | r :: rest, _, _, inv => by
    rw [List.foldl_cons]
    have step := startInv_fold rest (startInv_step inv r)
    simpa [List.append_assoc] using step

/-- Both startup routes: the facts built from each row's latest revision are exact (no validity
premise). -/
theorem factsExact_ofState (state : State) : FactsExact (AttemptFacts.ofState state) state := by
  have start : StartInv [] (({} : AttemptFacts), ({} : RowKeys)) :=
    ⟨fun _ _ => by simp, fun _ _ => by simp [Std.TreeMap.get?_eq_getElem?]⟩
  have entry := (startInv_fold state.revisions.newest start).2
  intro caller id
  have spine : state.revisions.toList.reverse = state.revisions.newest := by
    rw [FvapiProof.Store.Hist.toList_def, List.reverse_reverse]
  unfold AttemptFacts.ofState AttemptFacts.get attemptsOf
  rw [entry caller id, spine, List.nil_append]
  cases found : state.revisions.newest.find? (rowKey caller id) with
  | none => simpa using rowFacts_empty
  | some r =>
    simp only [Option.bind_some, Option.map_some]
    unfold startEntry
    cases e : r.attempts.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      rw [FvapiProof.Store.Hist.drop_eq, List.drop_zero]
      exact rowFacts_full _
    · simp only [↓reduceIte, Option.getD_none, Option.getD_some]
      have nil : r.attempts.toList = [] := by
        rw [FvapiProof.Store.Hist.isEmpty_eq] at e
        exact List.isEmpty_iff.mp e
      rw [nil]
      exact rowFacts_empty

/-- Genesis: no revisions, empty sidecars. -/
theorem genesis_facts {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder sha256 store now = .ok root) :
    FactsExact root.points.facts root.state := by
  have empty : root.points = {} := by
    unfold sealGenesisLive at sealed
    exact FvapiProof.Store.A2Points.finishLive_points sealed
  rw [empty, FvapiProof.Store.N6Seal.finishLive_state sealed]
  exact factsExact_empty rfl

/-- Both startup routes: the opened root's facts are exact for its state. -/
theorem startup_facts {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    FactsExact sealed.points.facts sealed.state := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  rw [FvapiProof.Store.A2Points.reconstruct_points recon]
  exact factsExact_ofState sealed.state

/-! ### The switched decisions = the frozen ones -/

theorem attemptAppend_facts (f : RowAttempts) (old : Row) (a : Attempt)
    (facts : RowFacts f old.attempts.toList) :
    (a.shapeFast && (a.event == old.attempts.length + 1 &&
      match f.latest.get? a.number with
      | none => a.number == f.max + 1 && a.version == 1
      | some p => a.version == p.version + 1 && (a.claimed == p.claimed && a.expires == p.expires)))
      = Decidable.decide (AttemptAppend old a) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  unfold AttemptAppend AttemptEvolution
  rw [facts.latest a.number, ← latestAttempt_eq, facts.max, ← attemptCount_eq]
  cases latestAttempt old.attempts a.number <;>
    simp [Attempt.shapeFast_iff, Bool.and_eq_true, beq_iff_eq]

/-- `attemptAppendA7` over facts exact for `state` = the frozen `AttemptAppend` decision, for
every row the chain reads through `latestRow state`. -/
theorem attemptAppendA7_eq {ov : A3Overlay} {state : State}
    (exact : FactsExact ov.points.facts state) {caller id : String} {old : Row}
    (found : latestRow state caller id = some old) (a : Attempt) :
    attemptAppendA7 ov old a = Decidable.decide (AttemptAppend old a) := by
  obtain ⟨rfl, rfl⟩ := key_of_latest found
  have facts := exact old.caller old.id
  rw [attemptsOf_latest found] at facts
  exact attemptAppend_facts _ old a facts

theorem attemptShape_of_spec {a : Attempt} (shape : (FvapiSpec.StoreModel.toAttempt a).Shape) :
    a.Shape := by
  obtain ⟨number, version, event, claimed, expires, ended, times⟩ := shape
  refine ⟨number, version, event, claimed, expires, ?_, times⟩
  cases s : a.state <;>
    simp_all [FvapiSpec.StoreModel.toAttempt, FvapiSpec.StoreModel.toAttemptState]

/-- `old`'s own history facts from the state's validity (spec `Row.Valid` through `toRow`). -/
theorem old_history {state : State} (valid : (FvapiSpec.StoreModel.toState state).Valid)
    {old : Row} (member : old ∈ state.revisions.newest) :
    (∀ a ∈ old.attempts.toList, a.Shape) ∧
      old.attempts.toList.map Attempt.event = List.range' 1 old.attempts.toList.length := by
  have inSpec :
      FvapiSpec.StoreModel.toRow old ∈ (FvapiSpec.StoreModel.toState state).revisions := by
    simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron]
    exact List.mem_map_of_mem (List.mem_reverse.mpr member)
  obtain ⟨shape, -⟩ := FvapiProof.Store.Model.rowValid valid inSpec
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, shapes, events⟩ := shape
  refine ⟨fun a m => attemptShape_of_spec (shapes _ ?_), ?_⟩
  · simp only [FvapiSpec.StoreModel.toRow, FvapiSpec.StoreModel.chron]
    exact List.mem_map_of_mem (by simpa [FvapiProof.Store.Hist.toList_def] using m)
  · simpa [FvapiSpec.StoreModel.toRow, FvapiSpec.StoreModel.chron, List.map_map,
      Function.comp_def, FvapiSpec.StoreModel.toAttempt, FvapiProof.Store.Hist.toList_def]
      using events

theorem rowShape_split (r : Row) :
    r.Shape ↔ r.ScalarShape ∧ (∀ a ∈ r.attempts, a.Shape) ∧ EventsExact r.attempts := by
  simp only [Row.Shape, Row.ScalarShape, and_assoc]

theorem events_snoc {xs : List Attempt}
    (exact : xs.map Attempt.event = List.range' 1 xs.length) (a : Attempt) :
    (xs ++ [a]).map Attempt.event = List.range' 1 (xs ++ [a]).length ↔
      a.event = xs.length + 1 := by
  rw [List.map_append, exact, List.length_append, List.length_singleton, List.range'_concat]
  simp only [List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
  constructor <;> intro h <;> omega

/-- A successor whose attempts = a valid `old`'s + the appended one: its full shape = the scalar
conjuncts + the appended attempt's shape and ordinal. -/
theorem appendedShape_eq {old next : Row} {appended : Option Attempt}
    (attempts : next.attempts = old.attempts ++ appended.toList)
    (shapes : ∀ a ∈ old.attempts.toList, a.Shape)
    (events : old.attempts.toList.map Attempt.event = List.range' 1 old.attempts.toList.length) :
    appendedShape old next appended = Decidable.decide next.Shape := by
  have list : next.attempts.toList = old.attempts.toList ++ appended.toList := by
    rw [attempts, FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]
  have mem : ∀ x, x ∈ next.attempts ↔ x ∈ old.attempts.toList ∨ x ∈ appended.toList := by
    intro x
    rw [FvapiProof.Store.Hist.mem_iff, list, List.mem_append]
  have exactIff : EventsExact next.attempts ↔
      ∀ a ∈ appended, a.event = old.attempts.length + 1 := by
    unfold EventsExact
    rw [FvapiProof.Store.Hist.length_eq next.attempts, list]
    cases appended with
    | none => simpa using events
    | some a =>
      rw [Option.toList_some, events_snoc events a, FvapiProof.Store.Hist.length_eq old.attempts]
      simp
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, rowShape_split, exactIff]
  cases appended with
  | none =>
    show (Decidable.decide next.ScalarShape && true) = true ↔ _
    rw [Bool.and_true, decide_eq_true_iff]
    constructor
    · intro scalar
      refine ⟨scalar, fun x m => ?_, fun a ha => by simp at ha⟩
      rcases (mem x).mp m with older | absent
      · exact shapes x older
      · simp at absent
    · exact fun h => h.1
  | some a =>
    show (Decidable.decide next.ScalarShape &&
      (a.shapeFast && a.event == old.attempts.length + 1)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_iff, Attempt.shapeFast_iff, beq_iff_eq]
    constructor
    · rintro ⟨scalar, shape, event⟩
      refine ⟨scalar, fun x m => ?_, fun b hb => ?_⟩
      · rcases (mem x).mp m with older | here
        · exact shapes x older
        · rw [Option.toList_some, List.mem_singleton] at here
          rw [here]
          exact shape
      · rw [Option.mem_def, Option.some.injEq] at hb
        rw [← hb]
        exact event
    · rintro ⟨scalar, all, event⟩
      exact ⟨scalar, all a ((mem a).mpr (Or.inr (by simp))), event a rfl⟩

theorem updateShapeA7_eq {state : State} (valid : (FvapiSpec.StoreModel.toState state).Valid)
    {caller id : String} {old : Row} (found : latestRow state caller id = some old) (u : Update)
    (now : Nat) :
    updateShapeA7 state old u now = Decidable.decide (updateRow state old u now).Shape :=
  have history := old_history valid (FvapiProof.Store.A4Overflow.mem_of_latestRow found)
  appendedShape_eq rfl history.1 history.2

theorem admitShapeA7_eq {state : State} (valid : (FvapiSpec.StoreModel.toState state).Valid)
    {caller id : String} {old : Row} (found : latestRow state caller id = some old)
    (a : Admission) (now : Nat) :
    admitShapeA7 state old a now = Decidable.decide (admitRow state old a now).Shape :=
  have history := old_history valid (FvapiProof.Store.A4Overflow.mem_of_latestRow found)
  appendedShape_eq rfl history.1 history.2

end FvapiProof.Store.A7Facts
