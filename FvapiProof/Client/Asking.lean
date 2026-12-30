import FvapiProof.Bundle.Rules
import FvapiProof.Client.Grows
import FvapiProof.Client.Lines
import FvapiProof.Wire.Response

/-! What the service is asked + what is made of its answers (contract U9 B). -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes)
open Fvapi.Client FvapiSpec.Client

/-! ## Three digits -/

theorem words_number (n : Nat) :
    FvapiSpec.Bundle.words (toString n) = (Nat.toDigits 10 n).flatMap String.utf8EncodeChar := by
  refine (FvapiProof.Bundle.oct_path _).trans ?_
  rw [Nat.toString_eq_repr, Nat.toList_repr]

theorem encode_digit : ∀ d : Fin 10,
    String.utf8EncodeChar (Nat.digitChar d.val) = [(48 + d.val).toUInt8] := by decide

theorem digit_words {byte : UInt8} (least : 48 ≤ byte.toNat) (most : byte.toNat ≤ 57) :
    (Nat.toDigits 10 (byte.toNat - 48)).flatMap String.utf8EncodeChar = [byte] := by
  rw [Nat.toDigits_of_lt_base (by omega)]
  have one := encode_digit ⟨byte.toNat - 48, by omega⟩
  simp only at one
  rw [List.flatMap_cons, one, List.flatMap_nil, List.append_nil, Nat.add_sub_of_le least]
  simp

theorem status_words {digits : Bytes} {status : Nat} (same : Heard.status? digits = some status)
    (least : 100 ≤ status) : FvapiSpec.Bundle.words (toString status) = digits.data.toList := by
  rw [Heard.status?] at same
  split at same
  · rename_i fine
    obtain ⟨three, all⟩ := fine
    have value := Option.some.inj same
    rw [← Array.foldl_toList] at value
    have length : digits.data.toList.length = 3 := by rw [← three]; exact Array.length_toList
    have all : ∀ byte ∈ digits.data.toList, 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 := by
      intro byte inside
      have := Array.all_eq_true_iff_forall_mem.mp all byte (Array.mem_toList_iff.mp inside)
      simpa [UInt8.le_iff_toNat_le] using this
    generalize digits.data.toList = list at *
    match list, length with
    | [a, b, c], _ =>
      obtain ⟨a1, a2⟩ := all a (by simp)
      obtain ⟨b1, b2⟩ := all b (by simp)
      obtain ⟨c1, c2⟩ := all c (by simp)
      simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at value
      rw [words_number, ← value, ← Nat.toDigits_append_toDigits (by decide) (by omega) (by omega),
        ← Nat.toDigits_append_toDigits (by decide) (by omega) (by omega), List.flatMap_append,
        List.flatMap_append, digit_words a1 a2, digit_words b1 b2, digit_words c1 c2]
      rfl
  · cases same

/-! ## One answer -/

/-- What was heard was said, where it is an answer. -/
def Comes (log : Log) (service : Service) (request : Request) (heard : Heard) : Prop :=
  ∀ status response, heard = .answer status response → Answers log service request status response

theorem read_answer {service : Service} {request : Request} {ended : Ended} {status : Nat}
    {response : Fvapi.Wire.Response}
    (same : Heard.read service request ended = .answer status response) :
    ended.exit = 0 ∧ ended.more = false ∧ ∃ body : Bytes,
      ended.out.data.toList = body.data.toList ++ FvapiSpec.Bundle.words (toString status) ∧
      100 ≤ status ∧ status ≤ 599 ∧
      FvapiSpec.Wire.ResponseOutcome request.route status body (.ok response) := by
  rw [Heard.read] at same
  split at same
  · cases same
  · rename_i fits
    split at same
    · cases same
    · rename_i ended_
      dsimp only at same
      split at same
      · cases same
      · rename_i found digits
        split at same
        · cases same
        · rename_i range
          split at same
          · rename_i answer decided
            cases same
            have more : ended.more = false := by
              cases h : ended.more with
              | false => rfl
              | true => exact absurd (.inr h) fits
            refine ⟨Classical.not_not.mp ended_, more, ended.out.extract 0 (ended.out.size - 3), ?_,
              by omega, by omega, (FvapiProof.Wire.response_exact _ _ _ _).mp decided⟩
            rw [status_words digits (by omega)]
            change _ = FvapiProof.Bundle.oct _ ++ FvapiProof.Bundle.oct _
            rw [FvapiProof.Bundle.oct_extract, FvapiProof.Bundle.oct_extract, List.drop_zero,
              Nat.sub_zero, List.take_of_length_le (i := ended.out.size - (ended.out.size - 3))]
            · exact (List.take_append_drop _ _).symm
            · rw [List.length_drop, FvapiProof.Bundle.oct_length]
              exact Nat.le_refl _
          · cases same
          · split at same <;> cases same

/-! ## Several side by side -/

/-- The lists go side by side, each pair `R`. -/
inductive Both {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Both R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Both R as bs →
      Both R (a :: as) (b :: bs)

theorem Both.mono {α β : Type} {R R' : α → β → Prop} (weaker : ∀ a b, R a b → R' a b)
    {as : List α} {bs : List β} (both : Both R as bs) : Both R' as bs := by
  induction both with
  | nil => exact .nil
  | cons one _ more => exact .cons (weaker _ _ one) more

theorem Both.second {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (both : Both R as bs) : (as.zip bs).map (·.2) = bs := by
  induction both with
  | nil => rfl
  | cons _ _ more => rw [List.zip_cons_cons, List.map_cons, more]

theorem hear_both {service : Service} {log : Log} {all : List Sent} {said : List Ended}
    (inside : ⟨.send all, said⟩ ∈ log) : ∀ (requests : List Request) (runs : List Sent)
      (ends : List Ended) (place : Nat), requests.mapM (Curl.sent service) = some runs →
      (∀ at_ run, runs[at_]? = some run → all[place + at_]? = some run) →
      (∀ at_ one, ends[at_]? = some one → said[place + at_]? = some one) →
      Both (Comes log service) requests (hear service requests ends)
  | [], _, _, _, _, _, _ => .nil
  | request :: requests, runs, ends, place, sent, runsAt, endsAt => by
    rw [List.mapM_cons] at sent
    obtain ⟨run, one, sent⟩ := Option.bind_eq_some_iff.mp sent
    obtain ⟨others, rest, sent⟩ := Option.bind_eq_some_iff.mp sent
    cases Option.some.inj sent
    have later := hear_both (service := service) inside requests others
    cases ends with
    | nil =>
      rw [hear]
      refine .cons (fun _ _ same => by cases same) (later [] (place + 1) rest
        (fun at_ run there => ?_) fun at_ one there => by simp at there)
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact runsAt (at_ + 1) run there
    | cons ended ends =>
      rw [hear]
      refine .cons (fun status response same => ?_) (later ends (place + 1) rest
        (fun at_ run there => ?_) fun at_ one there => ?_)
      · obtain ⟨exit, more, body, out, range⟩ := read_answer same
        exact ⟨all, said, place, run, ended, body, inside, runsAt 0 run rfl, endsAt 0 ended rfl,
          sent_sends one, exit, more, out, range⟩
      · rw [Nat.add_assoc, Nat.add_comm 1]
        exact runsAt (at_ + 1) run there
      · rw [Nat.add_assoc, Nat.add_comm 1]
        exact endsAt (at_ + 1) one there

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {list : List α} {images : List β},
    list.mapM f = some images → ∀ image ∈ images, ∃ one ∈ list, f one = some image
  | [], images, same, image, inside => by
    cases Option.some.inj same
    cases inside
  | first :: rest, images, same, image, inside => by
    rw [List.mapM_cons] at same
    obtain ⟨one, first', same⟩ := Option.bind_eq_some_iff.mp same
    obtain ⟨others, rest', same⟩ := Option.bind_eq_some_iff.mp same
    cases Option.some.inj same
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨first, by simp, first'⟩
    · obtain ⟨other, member, same⟩ := mapM_mem rest' image inside
      exact ⟨other, by simp [member], same⟩

theorem replaced_both {R : Request → Heard → Prop} {late : Request × Heard → Bool}
    (is : ∀ request heard, late (request, heard) = heard.again request) {requests : List Request}
    {heard : List Heard} (both : Both R requests heard) : ∀ {second : List Heard},
    Both R (((requests.zip heard).filter late).map (·.1)) second →
      Both R requests (replaced (requests.zip heard) second) := by
  induction both with
  | nil => exact fun _ => .nil
  | @cons request heard _ _ one _ more =>
    intro second others
    rw [List.zip_cons_cons, replaced.eq_def]
    dsimp only
    rw [List.zip_cons_cons, List.filter_cons, is] at others
    split at others
    · rename_i again
      rw [List.map_cons] at others
      cases others with
      | cons first others =>
        simp only [again, ↓reduceIte]
        exact .cons first (more others)
    · rename_i again
      simp only [again]
      exact .cons one (more others)

/-! ## As parts of a run -/

theorem Grown.subset {P : Ask → Prop} {first second : Log} (grown : Grown P first second) :
    first ⊆ second := fun _ inside => grown.mem inside

variable {hash : Bytes → String} {args : List String} {base : Log} {service : Service}

/-- He brings no export of his own: the service may be asked. -/
def Online (args : List String) : Prop :=
  ∃ command said others, Line args command said others ∧ said.lookup "--export" = none

theorem comes_mono {first second : Log} (inside : first ⊆ second) (request : Request)
    (heard : Heard) (comes : Comes first service request heard) :
    Comes second service request heard :=
  fun status response same => Answers.mono (comes status response same) inside

theorem sending_does (online : Online args) (set : Set base service) {requests : List Request}
    (proper : ∀ request ∈ requests, Proper hash args base request) :
    Does (Allowed hash args base) (sending service requests)
      fun log heard => Both (Comes log service) requests heard := by
  refine .of_goes fun start => ?_
  rw [sending]
  split
  · rename_i runs sent
    refine goes_put ⟨online, fun run inside => ?_⟩ .refl fun ends grown =>
      goes_pure grown (hear_both last_mem requests runs ends 0 sent (fun at_ run there => ?_)
        fun at_ one there => ?_)
    · obtain ⟨request, member, sent⟩ := mapM_mem sent run inside
      exact ⟨service, request, set, proper request member, sent_sends sent⟩
    · rwa [Nat.zero_add]
    · rwa [Nat.zero_add]
  · exact goes_stop .refl trivial

theorem exchange_does (online : Online args) (set : Set base service) :
    ∀ (pauses : List Nat) (requests : List Request),
      (∀ request ∈ requests, Proper hash args base request) →
      Does (Allowed hash args base) (exchange service pauses requests)
        fun log heard => Both (Comes log service) requests heard
  | [], _, proper => sending_does online set proper
  | pause :: pauses, requests, proper => by
    refine .of_goes fun start => ?_
    rw [exchange]
    refine goes_bind (sending_does online set proper) .refl fun log heard _ grown both => ?_
    dsimp only
    split
    · refine goes_pure grown ?_
      rw [both.second]
      exact both
    · refine goes_put trivial grown fun _ grown => ?_
      refine goes_bind (exchange_does online set pauses _ fun request inside => ?_) grown
        fun log' second more grown others => goes_pure grown (replaced_both (fun _ _ => rfl)
          (both.mono (comes_mono ?_)) others)
      · obtain ⟨pair, there, rfl⟩ := List.mem_map.mp inside
        exact proper _ (List.of_mem_zip (List.mem_filter.mp there).1).1
      · exact fun one inside => more.mem (by simp [inside])

/-- One request, up to three times. -/
theorem ask_does (online : Online args) (set : Set base service) {request : Request}
    (proper : Proper hash args base request) :
    Does (Allowed hash args base) (Fvapi.Client.ask service request)
      fun log heard => Comes log service request heard := by
  refine .of_goes fun start => ?_
  rw [Fvapi.Client.ask]
  refine goes_bind (exchange_does online set [1, 2] [request] (by simpa using proper)) .refl
    fun log heard _ grown both => goes_pure grown ?_
  cases both with
  | cons one _ => exact one

end FvapiProof.Client
