import Fvapi.Client.Run
import FvapiProof.Bundle.Claims
import FvapiProof.Client.Answer
import FvapiProof.Client.Objects
import FvapiProof.DigestAnswer

/-! The archive of a name, opened: the bundle in it, by the log (contract U9 C1, E1). -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes Bundle)
open Fvapi.Client FvapiSpec.Client

variable {hash : Bytes → String} {args : List String} {base now : Log} {service : Service}

/-- Where the cache keeps an object of this name. -/
theorem path_lies {log : Log} {cache name : String} (there : ⟨.start cache, .ok ()⟩ ∈ log)
    (sha : Sha256 name) : Lies log name (objectPath cache name) := by
  have long : 2 ≤ name.toList.length := by
    have size : name.utf8ByteSize = 64 := sha.1
    have most := FvapiProof.DigestAnswer.size_ofList name.toList
    rw [String.ofList_toList, size] at most
    omega
  refine ⟨cache, String.ofList (name.toList.take 2), String.ofList (name.toList.drop 2), there, ?_,
    ?_, rfl⟩
  · rw [← String.ofList_append, List.take_append_drop, String.ofList_toList]
  · rw [String.length_ofList, List.length_take]
    omega

/-- A whole bundle that `agrees` stands in the bytes, or there is none. -/
theorem opened_does {sha256 : String} {agrees : Bytes → Bundle → Bool} (name : Sha256 sha256)
    (got : Except String Bytes) :
    Does (Allowed hash args service base) (opened hash sha256 agrees got) fun _ out =>
      ∀ bundle said, out = .ok (bundle, said) → said = sha256 ∧ ∃ bytes, got = .ok bytes ∧
        agrees bytes bundle = true ∧ FvapiSpec.Bundle.Whole hash bundle ∧
        bytes.data.toList = FvapiSpec.Bundle.archive (FvapiSpec.Bundle.content bundle) := by
  refine .of_goes fun start => ?_
  rw [opened.eq_def]
  split
  · exact goes_pure .refl fun _ _ bad => by cases bad
  · rename_i bytes
    split
    · exact goes_put name .refl fun _ grown => goes_pure grown fun _ _ bad => by cases bad
    · rename_i bundle read_
      split
      · rename_i fine
        refine goes_pure .refl fun other said same => ?_
        cases same
        exact ⟨rfl, bytes, rfl, fine, (FvapiProof.Bundle.Claims.bundles hash bytes bundle).mp read_⟩
      · exact goes_put name .refl fun _ grown => goes_pure grown fun _ _ bad => by cases bad

/-- The archive of this name, from the cache or from the service, + the bundle in it. -/
theorem brought_leads {settings : Settings} {promised : Bool} {sha256 : String}
    {fits : Bytes → Bool} {agrees : Bytes → Bundle → Bool} (clean : Clean hash args service now)
    (asked : ∃ variables, ⟨.environment, variables⟩ ∈ now) (online : Online args)
    (serves : Serves service now settings) (name : Sha256 sha256)
    (proper : Proper hash args now (Request.archive sha256))
    (right : ∀ bytes, fits bytes = true → hash bytes = sha256) :
    Leads hash args service now
      (archive settings promised sha256 fits >>= opened hash sha256 agrees)
      fun log out => ∀ bundle said, out = .ok (bundle, said) → said = sha256 ∧ ∃ archive,
        hash archive = sha256 ∧ Brought hash log archive bundle ∧ agrees archive bundle = true := by
  refine leads_bind ((archive_does online serves name proper right).leads clean asked)
    fun log got more clean came => ?_
  refine ((opened_does name got).leads clean (asked.imp fun _ there => more.subset there)).mono
    fun last out more' holds bundle said same => ?_
  obtain ⟨rfl, bytes, got_, fine, whole, text⟩ := holds bundle said same
  obtain ⟨fits_, came⟩ := came bytes got_
  have digest := right bytes fits_
  subst digest
  exact ⟨rfl, bytes, rfl, {
    named := name
    came := came.imp (more'.subset ·) fun ⟨⟨set, answers⟩, kept⟩ =>
      ⟨⟨service, Set.mono set (more.trans more').subset, Answers.mono answers more'.subset⟩,
        more'.subset kept⟩
    whole
    text }, fine⟩

omit hash service now in
theorem asked_route {log : Log} {request : Request} (own : Asked args log request) :
    request.route = .lookup ∨ request.route = .entry ∨ request.route = .check := by
  cases own with
  | lookup => exact .inl rfl
  | entry => exact .inr (.inl rfl)
  | check => exact .inr (.inr rfl)

/-- The bundle that this answer speaks of. -/
theorem offered_leads {settings : Settings} {answer : Fvapi.Json.Value} {request : Request}
    {agrees : Bytes → Bundle → Bool} (clean : Clean hash args service now)
    (asked : ∃ variables, ⟨.environment, variables⟩ ∈ now) (online : Online args)
    (serves : Serves service now settings)
    (own : Asked args now request) (answered : Answered now request 200 (.json answer)) :
    Leads hash args service now (offered hash settings answer agrees) fun log out =>
      ∀ bundle said, out = .ok (bundle, said) → ∃ archive, hash archive = said ∧
        Brought hash log archive bundle ∧ agrees archive bundle = true := by
  have learnt : Learnt args now answer := ⟨request, own, answered⟩
  obtain ⟨other, set, answers⟩ := answered
  obtain ⟨own, name, there, named, sha⟩ := answer_bundle (asked_route own) answers
  rw [offered]
  have first : (reference answer).1 = name := by
    simp [reference, there, textAt, named, Fvapi.Json.Value.asStr?]
  generalize reference answer = pair at first
  obtain ⟨sha256, size⟩ := pair
  cases first
  refine (brought_leads clean asked online serves sha (.archive sha (.inr ⟨answer,
    learnt, .inl (by rw [there]; exact named)⟩)) fun bytes fine =>
      (((FvapiProof.Bundle.Claims.takes hash).1 size sha256 bytes).mp fine).digest).mono
        fun _ _ _ holds bundle said same => ?_
  obtain ⟨rfl, archive, digest, rest⟩ := holds bundle said same
  exact ⟨archive, digest, rest⟩

end FvapiProof.Client
