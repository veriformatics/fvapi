import FvapiProof.Store.LiveWalk
import FvapiProof.Store.HistModel
import FvapiProof.Store.StartupCandidates
import FvapiProof.Store.SurfacePrivate

open private Fvapi.Store.appendItems Fvapi.Store.buildCheckpoint Fvapi.Store.refreshKind
  Fvapi.Store.refreshViews Fvapi.Store.finish Fvapi.Store.finishLive from Fvapi.Store.Seal
open private Fvapi.Store.writeDirectory from Fvapi.Store.Prepare
open private Fvapi.Store.insertObject Fvapi.Store.objectAddress Fvapi.Store.CandidateData.objects
  from Fvapi.Store.Candidates

/-! Store walks SW-K1: the shipped seal (`sealBatchLive`, `sealGenesisLive`) refines the frozen
seal (`sealBatch`, `sealGenesis`): the same first error, else the same state, candidate data,
layout, reference and CURRENT bytes; `fresh` = the frozen closure reads outside the previous live
set, in order. Premise: the previous live set is sound over the candidate (`LiveSound`); the seal's
own appends only add objects (`Keeps`), so soundness reaches the closure walk. -/
namespace FvapiProof.Store.LiveSeal

open Fvapi.Store FvapiProof.Store.LiveWalk FvapiProof.Store.TierB

/-! ### Candidate data only grows -/

/-- `after` holds every object `before` holds, byte for byte. -/
def Keeps (before after : CandidateData) : Prop :=
  ∀ key bytes, before.observe key = .bytes bytes → after.observe key = .bytes bytes

theorem keeps_refl (data : CandidateData) : Keeps data data := fun _ _ held => held

theorem keeps_trans {first second third : CandidateData} (a : Keeps first second)
    (b : Keeps second third) : Keeps first third :=
  fun key bytes held => b key bytes (a key bytes held)

theorem insertObject_keeps {before after : CandidateData} {reference : ObjectRef} {bytes : Bytes}
    (inserted : Fvapi.Store.insertObject before reference bytes = .ok after) :
    Keeps before after := by
  intro key existing heldAt
  rw [FvapiProof.Store.Startup.insert_object_observe before after reference bytes inserted key]
  by_cases same : key = objectKey reference
  · subst same
    simp only [↓reduceIte]
    unfold CandidateData.observe at heldAt
    unfold Fvapi.Store.insertObject at inserted
    dsimp only at inserted
    cases found : (Fvapi.Store.CandidateData.objects before).get?
        (Fvapi.Store.objectAddress (objectKey reference)) with
    | none =>
      rw [found] at heldAt
      cases heldAt
    | some stored =>
      rw [found] at heldAt inserted
      simp only [Option.map_some, Option.getD_some, SourceRead.bytes.injEq] at heldAt
      subst heldAt
      dsimp only at inserted
      split at inserted
      · next equal => rw [equal]
      · cases inserted
  · simp only [same, ↓reduceIte]
    exact heldAt

theorem putRecord_keeps {before after : CandidateData} {hash : Hash} {kind : Kind}
    {payload : Fvapi.Json.Value} {reference : AnyRecordRef}
    (stored : before.putRecord hash kind payload = .ok (after, reference)) :
    Keeps before after := by
  unfold CandidateData.putRecord at stored
  dsimp only at stored
  split at stored
  next invalid =>
    change (Except.error (.corrupt .reference) : Except ReadError (CandidateData × AnyRecordRef)) =
      .ok (after, reference) at stored
    cases stored
  next valid =>
    change Except.bind (decodeRecord kind (encodeRecord kind payload)) (fun _ =>
      (Fvapi.Store.insertObject before
        (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).length⟩)
        (encodeRecord kind payload)).map (fun result =>
          (result, (⟨kind, hash (encodeRecord kind payload),
            (encodeRecord kind payload).length⟩ : AnyRecordRef)))) =
      .ok (after, reference) at stored
    cases decoded : decodeRecord kind (encodeRecord kind payload) with
    | error error => rw [decoded] at stored; cases stored
    | ok value =>
      simp only [decoded, Except.bind] at stored
      cases inserted : Fvapi.Store.insertObject before
          (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).length⟩)
          (encodeRecord kind payload) with
      | error error => rw [inserted] at stored; cases stored
      | ok result =>
        rw [inserted] at stored
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at stored
        obtain ⟨rfl, -⟩ := stored
        exact insertObject_keeps inserted

theorem foldlM_keeps {α : Type} (f : CandidateData → α → Except ReadError CandidateData)
    (step : ∀ data item after, f data item = .ok after → Keeps data after) :
    ∀ (items : List α) (initial result : CandidateData),
      items.foldlM f initial = .ok result → Keeps initial result
  | [], initial, result, ran => by
    simp only [List.foldlM_nil] at ran
    cases ran
    exact keeps_refl initial
  | item :: rest, initial, result, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨middle, first, ran⟩ := bind_eq_ok ran
    exact keeps_trans (step initial item middle first) (foldlM_keeps f step rest middle result ran)

theorem forIn_keeps {α σ : Type} (project : σ → CandidateData)
    (f : α → σ → Except ReadError (ForInStep σ))
    (step : ∀ item state out, f item state = .ok out → Keeps (project state) (project out.value)) :
    ∀ (items : List α) (initial result : σ),
      forIn items initial f = .ok result → Keeps (project initial) (project result)
  | [], initial, result, ran => by
    simp only [List.forIn_nil] at ran
    cases ran
    exact keeps_refl _
  | item :: rest, initial, result, ran => by
    rw [List.forIn_cons] at ran
    obtain ⟨stepped, first, ran⟩ := bind_eq_ok ran
    have keepFirst := step item initial stepped first
    cases stepped with
    | done state =>
      simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact keepFirst
    | yield state =>
      exact keeps_trans keepFirst (forIn_keeps project f step rest state result ran)

theorem writeDirectory_keeps (founder : String) (hash : Hash) :
    ∀ (fuel : Nat) (data : CandidateData) (directory : Directory) (after : CandidateData),
      Fvapi.Store.writeDirectory founder hash fuel data directory = .ok after → Keeps data after
  | 0, data, directory, after, written => by
    unfold Fvapi.Store.writeDirectory at written
    cases written
  | fuel + 1, data, directory, after, written => by
    unfold Fvapi.Store.writeDirectory at written
    simp only at written
    -- The node's own record after its children: `middle` → `after`.
    have tail : ∀ middle : CandidateData, Keeps data middle →
        (middle.putRecord hash Kind.historyNode (.object [("caller_id", .str founder),
          ("stream", streamValue directory.stream), ("level", .int directory.level),
          ("first", .int directory.range.first), ("last", .int directory.range.last),
          ("count", .int directory.range.count), ("blocks", .int directory.blocks),
          ("children", .arr directory.childrenValue)]) >>= fun written =>
          match written with
          | (stored, reference) =>
            if reference ≠ directory.ref.erase then
              (throw (ReadError.corrupt .graph) : Except ReadError Unit) >>= fun _ => pure stored
            else pure stored) = .ok after → Keeps data after := by
      intro middle keepMiddle ran
      obtain ⟨⟨stored, reference⟩, put, ran⟩ := bind_eq_ok ran
      dsimp only at ran
      split at ran
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
      · simp only [pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        exact keeps_trans keepMiddle (putRecord_keeps put)
    split at written
    · obtain ⟨middle, leaf, written⟩ := bind_eq_ok written
      simp only [pure, Except.pure, Except.ok.injEq] at leaf
      subst leaf
      exact tail data (keeps_refl data) written
    · obtain ⟨middle, children, written⟩ := bind_eq_ok written
      exact tail middle (foldlM_keeps _ (fun data child after ran =>
          writeDirectory_keeps founder hash fuel data child after ran) _ _ _ children) written

theorem prepareDirectory_keeps {founder : String} {hash : Hash} {data after : CandidateData}
    {directory : Directory} (prepared : prepareDirectory founder hash data directory = .ok after) :
    Keeps data after :=
  writeDirectory_keeps founder hash 6 data directory after prepared

theorem foldlM_keeps_by {α σ : Type} (project : σ → CandidateData)
    (f : σ → α → Except ReadError σ)
    (step : ∀ state item after, f state item = .ok after → Keeps (project state) (project after)) :
    ∀ (items : List α) (initial result : σ),
      items.foldlM f initial = .ok result → Keeps (project initial) (project result)
  | [], initial, result, ran => by
    simp only [List.foldlM_nil] at ran
    cases ran
    exact keeps_refl _
  | item :: rest, initial, result, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨middle, first, ran⟩ := bind_eq_ok ran
    exact keeps_trans (step initial item middle first)
      (foldlM_keeps_by project f step rest middle result ran)

theorem appendItems_keeps {founder : String} {hash : Hash} {generation : Nat}
    {initial : CandidateData} {old : Head} {values : List Fvapi.Json.Value} {data : CandidateData}
    {head : Head}
    (ran : Fvapi.Store.appendItems founder hash generation initial old values = .ok (data, head)) :
    Keeps initial data := by
  unfold Fvapi.Store.appendItems at ran
  dsimp only at ran
  obtain ⟨final, loop, ran⟩ := bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, -⟩ := ran
  refine forIn_keeps Prod.fst _ ?_ _ _ _ loop
  intro items state out stepped
  obtain ⟨⟨written, reference⟩, put, stepped⟩ := bind_eq_ok stepped
  split at stepped
  · obtain ⟨next, bad, -⟩ := bind_eq_ok stepped
    simp [throw, throwThe, MonadExceptOf.throw] at bad
  · obtain ⟨next, pureAt, stepped⟩ := bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at pureAt
    subst pureAt
    split at stepped
    · obtain ⟨failed, bad, -⟩ := bind_eq_ok stepped
      simp [throw, throwThe, MonadExceptOf.throw] at bad
    · obtain ⟨prepared, prepare, stepped⟩ := bind_eq_ok stepped
      simp only [pure, Except.pure, Except.ok.injEq] at stepped
      subst stepped
      exact keeps_trans (putRecord_keeps put) (prepareDirectory_keeps prepare)

theorem buildCheckpoint_keeps {founder : String} {hash : Hash} {state : State} {authority : Head}
    {initial : CandidateData} {kind : IndexKind} {data : CandidateData} {reference : AnyRecordRef}
    (ran : Fvapi.Store.buildCheckpoint founder hash state authority initial kind =
      .ok (data, reference)) : Keeps initial data := by
  unfold Fvapi.Store.buildCheckpoint at ran
  dsimp only at ran
  obtain ⟨final, loop, ran⟩ := bind_eq_ok ran
  have keepLoop : Keeps initial final.fst := by
    refine forIn_keeps Prod.fst _ ?_ _ _ _ loop
    intro items state out stepped
    obtain ⟨⟨written, reference⟩, put, stepped⟩ := bind_eq_ok stepped
    split at stepped
    · obtain ⟨next, bad, -⟩ := bind_eq_ok stepped
      simp [throw, throwThe, MonadExceptOf.throw] at bad
    · obtain ⟨next, pureAt, stepped⟩ := bind_eq_ok stepped
      simp only [pure, Except.pure, Except.ok.injEq] at pureAt
      subst pureAt
      split at stepped
      · obtain ⟨failed, bad, -⟩ := bind_eq_ok stepped
        simp [throw, throwThe, MonadExceptOf.throw] at bad
      · obtain ⟨prepared, prepare, stepped⟩ := bind_eq_ok stepped
        simp only [pure, Except.pure, Except.ok.injEq] at stepped
        subst stepped
        exact keeps_trans (putRecord_keeps put) (prepareDirectory_keeps prepare)
  exact keeps_trans keepLoop (putRecord_keeps ran)

theorem refreshKind_keeps {founder : String} {hash : Hash} {limits : Limits} {state : State}
    {authority : Head} {data : CandidateData} {kind : IndexKind} {view : IndexView}
    {freshCount freshBytes : Nat} {after : CandidateData} {result : IndexView}
    (ran : Fvapi.Store.refreshKind founder hash limits state authority data kind view freshCount
      freshBytes = .ok (after, result)) : Keeps data after := by
  unfold Fvapi.Store.refreshKind at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · obtain ⟨⟨built, reference⟩, builtAt, same⟩ := map_eq_ok ran
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, -⟩ := same
      exact buildCheckpoint_keeps builtAt
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -⟩ := ran
      exact keeps_refl data

theorem refreshViews_keeps {founder : String} {hash : Hash} {limits : Limits} {state : State}
    {authority : Head} {initial data : CandidateData} {old views : IndexViews}
    {enc : Event → Fvapi.Json.Value} {fresh : List Event}
    (ran : Fvapi.Store.refreshViews founder hash limits state authority initial old enc fresh =
      .ok (data, views)) : Keeps initial data := by
  rw [refreshViews_fold] at ran
  refine foldlM_keeps_by Prod.fst _ ?_ _ _ _ ran
  intro acc kind after stepped
  obtain ⟨⟨next, view⟩, nextAt, rfl⟩ := map_eq_ok stepped
  exact refreshKind_keeps nextAt

/-! ### Soundness carried along -/

theorem live_sound_empty (hash : Hash) (observe : ObjectObservations) (rank : ObjectKey → Nat) :
    LiveSound hash observe {} rank where
  entry := by
    intro key entry found
    simp [LiveSet.find?] at found
  closed := by
    intro key entry found
    simp [LiveSet.find?] at found
  backing := by
    intro key held
    simp [LiveSet.contains] at held

theorem sound_keeps {hash : Hash} {observe observe' : ObjectObservations} {live : LiveSet}
    {rank : ObjectKey → Nat} (sound : LiveSound hash observe live rank)
    (keeps : ∀ key bytes, observe key = .bytes bytes → observe' key = .bytes bytes) :
    LiveSound hash observe' live rank where
  entry := by
    intro key entry found
    obtain ⟨keyOf, bytes, value, observed, read, edges⟩ := sound.entry key entry found
    exact ⟨keyOf, bytes, value, keeps key bytes observed, read, edges⟩
  closed := sound.closed
  backing := by
    intro key held
    obtain ⟨entry, found⟩ := contains_iff.mp held
    obtain ⟨-, bytes, -, observed, -, -⟩ := sound.entry key entry found
    rw [sound.backing key held, observed, keeps key bytes observed]

/-! ### The refinement -/

/-- The sealed root's fields the refinement equates. -/
def project (root : SealedRoot) : State × CandidateData × RootLayout × AnyRecordRef × Bytes :=
  (root.state, root.data, root.layout, root.reference, root.current)

/-- A shipped seal against the frozen one: the same first error, or both succeed with equal
projections and `fresh` = the frozen closure reads outside the previous live set, in order. -/
def Refines (live : LiveSet) : Except ReadError SealedRoot → Except ReadError SealedRoot → Prop
  | .error first, .error second => first = second
  | .ok shipped, .ok frozen => project shipped = project frozen ∧
      shipped.fresh = frozen.frozenSelected.filter fun key => !live.contains key
  | _, _ => False

theorem refines_bind {α : Type} {live : LiveSet} {x : Except ReadError α}
    {f g : α → Except ReadError SealedRoot} (step : ∀ a, x = .ok a → Refines live (f a) (g a)) :
    Refines live (x >>= f) (x >>= g) := by
  cases hx : x with
  | error e =>
    show Refines live (.error e) (.error e)
    rfl
  | ok a => exact step a hx

theorem finishLive_refines {founder : String} {hash : Hash} {state : State} {data : CandidateData}
    {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)} {now : Nat}
    {rank : ObjectKey → Nat}
    (sound : LiveSound hash data.observe ((before.map Prod.snd).getD {}) rank) :
    Refines ((before.map Prod.snd).getD {})
      (Fvapi.Store.finishLive founder hash state data layout before now)
      (Fvapi.Store.finish founder hash state data layout (before.map Prod.fst) now) := by
  unfold Fvapi.Store.finishLive Fvapi.Store.finish
  dsimp only
  by_cases same : founder = state.founder
  case neg =>
    simp only [ne_eq, same, not_false_eq_true, ↓reduceIte]
    rfl
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte]
  apply refines_bind
  rintro ⟨written, reference⟩ put
  have matched := traverseLive_matches
    (sound_keeps sound (putRecord_keeps put)) (.record reference)
  simp only [visitList, List.map_cons, List.map_nil]
  revert matched
  generalize traverseLive hash written.observe ((Option.map Prod.snd before).getD {})
    addressKeyBudget {} [VisitTask.enter (ObjectRef.record reference)] [] = shipped
  generalize traverse hash written.observe addressKeyBudget []
    [VisitTask.enter (ObjectRef.record reference)] [] = frozen
  intro matched
  obtain ⟨shippedResult, found⟩ := shipped
  obtain ⟨frozenResult, selected⟩ := frozen
  cases shippedResult <;> cases frozenResult <;>
    simp_all [Matches, Refines, project, bind, Except.bind, pure, Except.pure]

theorem sealGenesisLive_refines (founder : String) (hash : Hash) (store : String) (now : Nat) :
    Refines {} (sealGenesisLive founder hash store now) (sealGenesis founder hash store now) :=
  finishLive_refines (before := none) (live_sound_empty hash _ (fun _ => 0))

theorem sealBatchLive_refines {founder : String} {hash : Hash} {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {rank : ObjectKey → Nat} (sound : LiveSound hash candidate.observe before.live rank) :
    Refines before.live (sealBatchLive founder hash limits before state candidate now)
      (sealBatch founder hash limits before state candidate now) := by
  unfold sealBatchLive sealBatch
  dsimp only
  apply refines_bind
  rintro ⟨first, authority⟩ firstAt
  apply refines_bind
  rintro ⟨second, requests⟩ secondAt
  apply refines_bind
  rintro ⟨third, answers⟩ thirdAt
  apply refines_bind
  rintro ⟨fourth, changes⟩ fourthAt
  apply refines_bind
  rintro ⟨fifth, views⟩ fifthAt
  have keeps := keeps_trans (appendItems_keeps firstAt) (keeps_trans (appendItems_keeps secondAt)
    (keeps_trans (appendItems_keeps thirdAt) (keeps_trans (appendItems_keeps fourthAt)
      (refreshViews_keeps fifthAt))))
  exact finishLive_refines (before := some (before.reference, before.live))
    (sound_keeps sound keeps)

/-! ### The frozen seal's `selected` = its root's closure visit reads -/

theorem finish_selected {founder : String} {hash : Hash} {state : State} {data : CandidateData}
    {layout : RootLayout} {previous : Option AnyRecordRef} {now : Nat} {root : SealedRoot}
    (finished : Fvapi.Store.finish founder hash state data layout previous now = .ok root) :
    root.frozenSelected = (visitList hash root.data.observe [] [.record root.reference]).2 := by
  unfold Fvapi.Store.finish at finished
  by_cases same : founder = state.founder
  case neg =>
    simp only [ne_eq, same, not_false_eq_true, ↓reduceIte] at finished
    cases finished
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at finished
  obtain ⟨⟨written, reference⟩, -, finished⟩ := bind_eq_ok finished
  try dsimp only at finished
  generalize visit : visitList hash written.observe [] [.record reference] = pair at finished
  obtain ⟨loaded, selected⟩ := pair
  obtain ⟨_, -, finished⟩ := bind_eq_ok finished
  simp only [pure, Except.pure, Except.ok.injEq] at finished
  subst finished
  dsimp only
  rw [visit]

theorem sealGenesis_selected {founder : String} {hash : Hash} {store : String} {now : Nat}
    {frozen : SealedRoot} (sealed : sealGenesis founder hash store now = .ok frozen) :
    frozen.frozenSelected = (visitList hash frozen.data.observe [] [.record frozen.reference]).2 :=
  finish_selected sealed

theorem sealBatch_selected {founder : String} {hash : Hash} {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {frozen : SealedRoot}
    (sealed : sealBatch founder hash limits before state candidate now = .ok frozen) :
    frozen.frozenSelected =
      (visitList hash frozen.data.observe [] [.record frozen.reference]).2 := by
  unfold sealBatch at sealed
  obtain ⟨⟨first, authority⟩, -, sealed⟩ := bind_eq_ok sealed
  obtain ⟨⟨second, requests⟩, -, sealed⟩ := bind_eq_ok sealed
  obtain ⟨⟨third, answers⟩, -, sealed⟩ := bind_eq_ok sealed
  obtain ⟨⟨fourth, changes⟩, -, sealed⟩ := bind_eq_ok sealed
  obtain ⟨⟨fifth, views⟩, -, sealed⟩ := bind_eq_ok sealed
  exact finish_selected sealed

end FvapiProof.Store.LiveSeal
