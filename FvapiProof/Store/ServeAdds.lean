import FvapiProof.Store.G4Step
import FvapiProof.Store.ServeRead

/-! What a turn puts on record (contract `docs/contracts/U4B-native.md` § 4, O7): the engine's
builder makes the records that `FvapiSpec.StoreServe.Brings` names, no other. -/

open private Fvapi.Store.CandidateData.logical Fvapi.Store.logicalAddress Fvapi.Store.insertObject
  from Fvapi.Store.Candidates
open private Fvapi.Store.attemptHead from FvapiRef.Store.Prepare
open private FvapiProof.Store.G4Step.logical_insert_get from FvapiProof.Store.G4Step

namespace FvapiProof.Store.ServeAdds

open Fvapi.Json (Value)
open Fvapi.Store
open FvapiProof.Store.G4Step (DataGrows dataGrows_refl dataGrows_trans putRecord_grows bind_grows)
open FvapiProof.Store.TierB (bind_eq_ok)
open FvapiSpec.StoreModel (toState toLogicalRef)

/-- A record that decodes as it was made. -/
def Decodes (kind : Kind) (payload : Value) : Prop :=
  ∃ value, decodeRecord kind (encodeRecord kind payload) = .ok value

/-- `Brings` in the engine's words, over the data that a turn leaves. -/
inductive Made (hash : Hash) (before next : State) (data : CandidateData) : ObjectKey → Prop
  | fact {logical : LogicalRef} {reference : AnyRecordRef} :
      toLogicalRef logical ∈ FvapiSpec.Store.logicalRefs (toState next) →
      (Fvapi.Store.CandidateData.logical data).get? (Fvapi.Store.logicalAddress logical) =
        some (logical, reference) → Made hash before next data (objectKey (.record reference))
  | content {audit : Audit} : audit ∈ next.audits.drop before.audits.length →
      Decodes .requestContent audit.context.content →
      Made hash before next data ⟨.record, hash (encodeRecord .requestContent
        audit.context.content)⟩
  | attempt {row : Row} {attempt : Attempt} : row ∈ next.revisions.drop before.revisions.length →
      attempt ∈ row.attempts.toList → Decodes .rowAttempt (attemptValue row.caller row.id attempt) →
      Made hash before next data ⟨.record, hash (encodeRecord .rowAttempt
        (attemptValue row.caller row.id attempt))⟩
  | listed {row : Row} {kind : Kind} {payload : Value} :
      row ∈ next.revisions.drop before.revisions.length → kind = .segment ∨ kind = .historyNode →
      Decodes kind payload → Made hash before next data ⟨.record, hash (encodeRecord kind payload)⟩

/-- `after` = `data` + such records, each under the name of its bytes. -/
structure Step (hash : Hash) (before next : State) (data after : CandidateData) : Prop where
  grows : DataGrows data after
  made : ∀ key bytes, after.observe key = .bytes bytes → data.observe key = .bytes bytes ∨
    Made hash before next after key ∧ hash bytes = key.digest

variable {hash : Hash} {before next : State} {data middle after : CandidateData}

theorem Made.keeps {key : ObjectKey} (made : Made hash before next data key)
    (grows : DataGrows data after) : Made hash before next after key := by
  cases made with
  | fact inside bound => exact .fact inside (grows.2 _ _ bound)
  | content inside decodes => exact .content inside decodes
  | attempt inside among decodes => exact .attempt inside among decodes
  | listed inside kind decodes => exact .listed inside kind decodes

theorem Step.refl (data : CandidateData) : Step hash before next data data :=
  ⟨dataGrows_refl data, fun _ _ there => .inl there⟩

theorem Step.trans (first : Step hash before next data middle)
    (second : Step hash before next middle after) : Step hash before next data after := by
  refine ⟨dataGrows_trans first.grows second.grows, fun key bytes there => ?_⟩
  rcases second.made key bytes there with there | made
  · exact (first.made key bytes there).imp_right fun ⟨made, named⟩ =>
      ⟨made.keeps second.grows, named⟩
  · exact .inr made

/-- One record put there. -/
theorem put_made {kind : Kind} {payload : Value} {reference : AnyRecordRef}
    (stored : data.putRecord hash kind payload = .ok (after, reference)) :
    reference = N4Spine.recordRef hash kind payload ∧ Decodes kind payload ∧
      ∀ key bytes, after.observe key = .bytes bytes → data.observe key = .bytes bytes ∨
        key = ⟨.record, hash (encodeRecord kind payload)⟩ ∧ bytes = encodeRecord kind payload := by
  obtain ⟨is, -, decodes, -⟩ := N4Spine.putRecord_held stored
  refine ⟨is, decodes, ?_⟩
  unfold CandidateData.putRecord at stored
  dsimp only at stored
  split at stored
  · cases stored
  obtain ⟨_, -, stored⟩ := bind_eq_ok stored
  obtain ⟨made, inserted, stored⟩ := bind_eq_ok stored
  cases stored
  intro key bytes there
  rw [Startup.insert_object_observe _ _ _ _ inserted] at there
  split at there
  · next same =>
    cases there
    exact .inr ⟨same, rfl⟩
  · exact .inl there

theorem put_step {kind : Kind} {payload : Value} {reference : AnyRecordRef}
    (stored : data.putRecord hash kind payload = .ok (after, reference))
    (why : Decodes kind payload →
      Made hash before next after ⟨.record, hash (encodeRecord kind payload)⟩) :
    Step hash before next data after := by
  obtain ⟨-, decodes, only⟩ := put_made stored
  refine ⟨putRecord_grows stored, fun key bytes there => ?_⟩
  rcases only key bytes there with there | ⟨rfl, rfl⟩
  · exact .inl there
  · exact .inr ⟨why decodes, rfl⟩

/-- A name that has been given leads to what it was given to. -/
theorem bound_there {logical : LogicalRef} {reference : AnyRecordRef}
    (bound : data.bind logical reference = .ok after) :
    (Fvapi.Store.CandidateData.logical after).get? (Fvapi.Store.logicalAddress logical) =
      some (logical, reference) := by
  unfold CandidateData.bind at bound
  dsimp only at bound
  split at bound
  · next existing stored found =>
    split at bound
    · next same =>
      cases bound
      rw [found, same.1, same.2]
    · cases bound
  · cases bound
    simp only
    rw [FvapiProof.Store.G4Step.logical_insert_get]
    simp

/-- A fact's record put there + named. -/
theorem fact_step {kind : Kind} {payload : Value} {reference : AnyRecordRef} {logical : LogicalRef}
    (stored : data.putRecord hash kind payload = .ok (middle, reference))
    (bound : middle.bind logical reference = .ok after)
    (inside : toLogicalRef logical ∈ FvapiSpec.Store.logicalRefs (toState next)) :
    Step hash before next data after := by
  obtain ⟨is, -, only⟩ := put_made stored
  refine ⟨dataGrows_trans (putRecord_grows stored) (bind_grows bound), fun key bytes there => ?_⟩
  rw [(StartupBind.bind_physical bound).1] at there
  rcases only key bytes there with there | ⟨rfl, rfl⟩
  · exact .inl there
  · have made := Made.fact (hash := hash) (before := before) inside (bound_there bound)
    rw [is] at made
    exact .inr ⟨made, rfl⟩

theorem bind_step {reference : AnyRecordRef} {logical : LogicalRef}
    (bound : data.bind logical reference = .ok after) : Step hash before next data after :=
  ⟨bind_grows bound, fun key bytes there => .inl (by
    rwa [(StartupBind.bind_physical bound).1] at there)⟩

/-- A loop each of whose turns makes such a step makes one. -/
theorem loop_step {α σ : Type} (at' : σ → CandidateData)
    {f : α → σ → Except ReadError (ForInStep σ)} : ∀ (items : List α) (start final : σ),
      (∀ item ∈ items, ∀ held out, f item held = .ok out →
        ∃ held', out = .yield held' ∧ Step hash before next (at' held) (at' held')) →
      forIn items start f = .ok final → Step hash before next (at' start) (at' final)
  | [], start, final, _, ran => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact .refl _
  | item :: items, start, final, each, ran => by
    rw [List.forIn_cons] at ran
    obtain ⟨out, first, ran⟩ := bind_eq_ok ran
    obtain ⟨held, rfl, step⟩ := each item List.mem_cons_self start out first
    exact step.trans (loop_step at' items held final
      (fun item inside => each item (List.mem_cons_of_mem _ inside)) ran)

section Attempts

variable {row : Row} (revised : row ∈ next.revisions.drop before.revisions.length)
include revised

theorem node_step {founder : String} {directory : Directory}
    (ran : N4Spine.nodeStep founder hash directory data = .ok after) :
    Step hash before next data after := by
  unfold N4Spine.nodeStep at ran
  obtain ⟨⟨stored, reference⟩, put, ran⟩ := bind_eq_ok ran
  dsimp only at ran
  split at ran
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact put_step put (.listed revised (.inr rfl))

theorem directory_step (founder : String) : ∀ (fuel : Nat) (data : CandidateData)
    (directory : Directory) (after : CandidateData),
      writeDirectory founder hash fuel data directory = .ok after →
        Step hash before next data after
  | 0, data, directory, after, written => by
    rw [N4Spine.writeDirectory_zero] at written
    cases written
  | fuel + 1, data, directory, after, written => by
    rw [N4Spine.writeDirectory_succ] at written
    obtain ⟨middle, children, step⟩ := bind_eq_ok written
    refine .trans ?_ (node_step revised step)
    cases directory with
    | leaf =>
      simp only [pure, Except.pure, Except.ok.injEq] at children
      subst children
      exact .refl _
    | branch _ _ _ _ _ kids =>
      exact K2Clean.foldlM_rel (Step hash before next) .refl .trans _
        (fun data child after ran => directory_step founder fuel data child after ran) kids _ _
        children

set_option hygiene false in
/-- The generation looked up, then an attempt, its segment + the nodes of its list, one after the
other. -/
local macro "attempts_added" : tactic => `(tactic| (
  cases found : introducedGeneration next (.row row.caller row.id row.revision) with
  | none => simp [found, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | some generation =>
    simp only [found, pure_bind] at ran
    obtain ⟨⟨final, head⟩, loop, ran⟩ := bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine loop_step (fun held : CandidateData × Head => held.1) _ _ _ ?_ loop
    rintro attempt inside ⟨held, head⟩ out ran
    obtain ⟨⟨one, fact⟩, first, ran⟩ := bind_eq_ok ran
    obtain ⟨⟨two, segment⟩, second, ran⟩ := bind_eq_ok ran
    split at ran
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
    · split at ran
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
      · obtain ⟨three, written, ran⟩ := bind_eq_ok ran
        simp only [pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        rw [Hist.drop_eq] at inside
        exact ⟨_, rfl, .trans (put_step first (.attempt revised (List.mem_of_mem_drop inside)))
          (.trans (put_step second (.listed revised (.inl rfl)))
            (directory_step revised _ _ _ _ _ written))⟩))

theorem attempts_step {readHead : HeadReader} {founder : String} {out : CandidateData × Value}
    (ran : Fvapi.Store.attemptHead readHead founder hash before next data row = .ok out) :
    Step hash before next data out.1 := by
  unfold Fvapi.Store.attemptHead at ran
  dsimp only at ran
  cases latest : latestRow before row.caller row.id with
  | none =>
    simp only [latest, pure_bind] at ran
    attempts_added
  | some old =>
    simp only [latest] at ran
    split at ran
    · simp only [pure_bind] at ran
      attempts_added
    · split at ran
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
      · simp only [pure_bind] at ran
        split at ran
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
        · first
            | simp only [pure_bind] at ran
            | simp only [pure, Except.pure] at ran
          attempts_added

end Attempts

set_option hygiene false in
/-- A fact that the state has is one of its names. -/
local macro "is_fact" : tactic => `(tactic| (
  rw [Hist.drop_eq] at inside
  have inside := List.mem_of_mem_drop inside
  simp only [FvapiSpec.Store.logicalRefs, List.mem_append]
  repeat first
    | exact .inr (List.mem_map.mpr ⟨_, List.mem_map_of_mem inside, rfl⟩)
    | exact .inr (List.mem_map.mpr ⟨_, inside, rfl⟩)
    | exact List.mem_map.mpr ⟨_, List.mem_map_of_mem inside, rfl⟩
    | refine .inl ?_))

/-- What the builder adds. -/
theorem records_step {readHead : HeadReader} {founder : String} {result : Result}
    (ran : prepareRecords readHead founder hash before data next result = .ok after) :
    Step hash before next data after := by
  unfold prepareRecords at ran
  dsimp only at ran
  obtain ⟨d1, l1, ran⟩ := bind_eq_ok ran
  obtain ⟨d2, l2, ran⟩ := bind_eq_ok ran
  obtain ⟨d3, l3, ran⟩ := bind_eq_ok ran
  obtain ⟨d4, l4, ran⟩ := bind_eq_ok ran
  obtain ⟨d5, l5, ran⟩ := bind_eq_ok ran
  obtain ⟨d6, l6, ran⟩ := bind_eq_ok ran
  obtain ⟨d7, l7, ran⟩ := bind_eq_ok ran
  obtain ⟨d8, l8, ran⟩ := bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  refine .trans (loop_step id _ _ _ (fun audit inside held out ran => ?_) l1)
    (.trans (loop_step id _ _ _ (fun origin inside held out ran => ?_) l2)
    (.trans (loop_step id _ _ _ (fun row inside held out ran => ?_) l3)
    (.trans (loop_step id _ _ _ (fun answer inside held out ran => ?_) l4)
    (.trans (loop_step id _ _ _ (fun pair inside held out ran => ?_) l5)
    (.trans (loop_step id _ _ _ (fun entry inside held out ran => ?_) l6)
    (.trans (loop_step id _ _ _ (fun pair inside held out ran => ?_) l7)
    (loop_step id _ _ _ (fun reference inside held out ran => ?_) l8)))))))
  · obtain ⟨⟨one, content⟩, first, ran⟩ := bind_eq_ok ran
    obtain ⟨⟨two, reference⟩, second, ran⟩ := bind_eq_ok ran
    obtain ⟨three, bound, ran⟩ := bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine ⟨_, rfl, .trans (put_step first (.content inside)) (fact_step second bound ?_)⟩
    is_fact
  · obtain ⟨⟨one, reference⟩, first, ran⟩ := bind_eq_ok ran
    obtain ⟨two, bound, ran⟩ := bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine ⟨_, rfl, fact_step first bound ?_⟩
    is_fact
  · obtain ⟨⟨one, attempts⟩, first, ran⟩ := bind_eq_ok ran
    obtain ⟨⟨two, reference⟩, second, ran⟩ := bind_eq_ok ran
    obtain ⟨three, bound, ran⟩ := bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine ⟨_, rfl, .trans (attempts_step inside first) (fact_step second bound ?_)⟩
    is_fact
  · obtain ⟨⟨one, reference⟩, first, ran⟩ := bind_eq_ok ran
    obtain ⟨two, bound, ran⟩ := bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine ⟨_, rfl, fact_step first bound ?_⟩
    is_fact
  · obtain ⟨entry, payload⟩ := pair
    obtain ⟨⟨one, reference⟩, first, ran⟩ := bind_eq_ok ran
    obtain ⟨two, bound, ran⟩ := bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine ⟨_, rfl, fact_step first bound ?_⟩
    is_fact
  · obtain ⟨⟨one, reference⟩, first, ran⟩ := bind_eq_ok ran
    obtain ⟨two, bound, ran⟩ := bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine ⟨_, rfl, fact_step first bound ?_⟩
    is_fact
  · obtain ⟨operation, payload⟩ := pair
    obtain ⟨⟨one, reference⟩, first, ran⟩ := bind_eq_ok ran
    obtain ⟨two, bound, ran⟩ := bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine ⟨_, rfl, fact_step first bound ?_⟩
    is_fact
  · obtain ⟨one, bound, ran⟩ := bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨_, rfl, bind_step bound⟩

/-! ## In the reviewed words -/

section Reviewed

open FvapiSpec.Store.Formats
open FvapiSpec.StoreModel (toAddress toAttempt toAudit toBytes toRow)
open FvapiProof.Store.ServeRead (observed)

/-- A record that decodes as it was made holds what it was made of. -/
theorem encoded {kind : Kind} {payload : Value} (decodes : Decodes kind payload) :
    FvapiSpec.Store.RecordEncoding (Convert.kind kind) payload
      (toBytes (encodeRecord kind payload)) := by
  obtain ⟨value, decodes⟩ := decodes
  have same : value = payload := by
    have is := decodes
    unfold decodeRecord at is
    split at is
    · cases is
    · next envelope _ =>
      split at is
      · next generic =>
        have same : envelope = makeEnvelope kind payload :=
          (F2Codec.print_injective generic.1).symm
        subst same
        rw [AdmissionLoans.decodePayload_ok is]
        simp [makeEnvelope, field, StartupProject.member_object]
      · cases is
  have outcome := (Formats.decode_record_exact kind (toBytes (encodeRecord kind payload))
    (.ok value)).mp (by rw [FvapiSpec.StoreModel.bytesRoundTrip, decodes]; rfl)
  cases outcome with
  | @ok envelope generic supported good => exact ⟨envelope, generic, supported, same, same ▸ good⟩

theorem made_brings {A : FvapiSpec.Store.AddressMap} {key : ObjectKey}
    (made : Made hash before next data key)
    (agree : ∀ logical ∈ FvapiSpec.Store.logicalRefs (toState next),
      toAddress data.address logical = A logical) :
    FvapiSpec.StoreServe.Brings (Convert.hash hash) A (toState before) (toState next)
      (Convert.key key) := by
  have revised : ∀ row ∈ next.revisions.drop before.revisions.length,
      toRow row ∈ (toState next).revisions.drop (toState before).revisions.length := by
    intro row inside
    show toRow row ∈ (next.revisions.toList.map toRow).drop
      (before.revisions.toList.map toRow).length
    rw [Hist.drop_eq, Hist.length_eq] at inside
    rw [List.length_map, ← List.map_drop]
    exact List.mem_map_of_mem inside
  cases made with
  | @fact logical reference inside bound =>
    have place : A (toLogicalRef logical) = Convert.record reference := by
      have is : data.address logical = reference := by
        unfold CandidateData.address
        rw [bound]
        simp only [↓reduceIte]
      rw [← agree _ inside]
      unfold toAddress
      rw [FvapiSpec.StoreModel.logicalRefRoundTrip, is]
      exact Formats.model_record _
    have brings := FvapiSpec.StoreServe.Brings.fact (hash := Convert.hash hash) (address := A)
      (before := toState before) inside
    rw [place] at brings
    rw [Formats.key_of_object]
    exact brings
  | @content audit inside decodes =>
    refine .content (audit := toAudit audit) ?_ (encoded decodes)
    show toAudit audit ∈ (next.audits.toList.map toAudit).drop
      (before.audits.toList.map toAudit).length
    rw [Hist.drop_eq, Hist.length_eq] at inside
    rw [List.length_map, ← List.map_drop]
    exact List.mem_map_of_mem inside
  | @attempt row attempt inside among decodes =>
    refine .attempt (row := toRow row) (attempt := toAttempt attempt) (revised _ inside)
      (List.mem_map_of_mem among) ?_
    show FvapiSpec.Store.RecordEncoding .rowAttempt
      (FvapiSpec.Store.attemptValue row.caller row.id (toAttempt attempt)) _
    rw [Formats.attempt_value_exact]
    exact encoded decodes
  | listed inside kind decodes =>
    refine .listed (revised _ inside) ?_ (encoded decodes)
    rcases kind with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

theorem observe_cases (data : CandidateData) (key : ObjectKey) :
    data.observe key = .missing ∨ ∃ bytes, data.observe key = .bytes bytes := by
  have each : ∀ found : Option Bytes, (found.map SourceRead.bytes).getD .missing = .missing ∨
      ∃ bytes, (found.map SourceRead.bytes).getD .missing = .bytes bytes := by
    intro found
    cases found with
    | none => exact .inl rfl
    | some bytes => exact .inr ⟨bytes, rfl⟩
  exact each _

theorem step_adds {A : FvapiSpec.Store.AddressMap} (step : Step hash before next data after)
    (agree : ∀ logical ∈ FvapiSpec.Store.logicalRefs (toState next),
      toAddress after.address logical = A logical) :
    FvapiSpec.StoreServe.Adds (Convert.hash hash) A (toState before) (toState next)
      (observed data.observe) (observed after.observe) := by
  intro key
  unfold observed
  rcases observe_cases data (Convert.keyBack key) with none' | ⟨bytes, held⟩
  · rcases observe_cases after (Convert.keyBack key) with none'' | ⟨bytes, there⟩
    · rw [none', none'']
      exact .inl rfl
    · rcases step.made _ _ there with held | ⟨made, named⟩
      · rw [none'] at held
        cases held
      refine .inr ⟨by rw [none']; rfl, ?_, toBytes bytes, by rw [there]; rfl, ?_⟩
      · have brings := made_brings made agree
        rwa [Formats.key_roundtrip_spec] at brings
      · show Convert.digest (hash bytes) = key.digest
        rw [named]
        exact (congrArg FvapiSpec.Store.ObjectKey.digest (Formats.key_roundtrip_spec key) :
          (Convert.key (Convert.keyBack key)).digest = key.digest)
  · rw [step.grows.1 _ _ held, held]
    exact .inl rfl

end Reviewed

end FvapiProof.Store.ServeAdds
