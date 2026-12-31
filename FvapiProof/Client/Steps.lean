import FvapiProof.Client.Asking

/-! What a run asks once + how often it sends (contract U9 B5, D; U10 H10): by the order of the
program's own steps, whatever the world answers. -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes Bundle)
open Fvapi.Client FvapiSpec.Client

variable {α β : Type} {flow : Flow α} {next : α → Flow β} {steps others all : List Kind}

/-! ## Two flows in one run -/

theorem runs_bind : ∀ {flow : Flow α} {log : Log} {result : Except Told β},
    Runs (flow >>= next) log result →
      (∃ told, Runs flow log (.error told) ∧ result = .error told) ∨
      ∃ value first rest, log = first ++ rest ∧ Runs flow first (.ok value) ∧
        Runs (next value) rest result
  | .done value, log, _, run => .inr ⟨value, [], log, rfl, .done, run⟩
  | .stop told, _, _, run => by
    cases run
    exact .inl ⟨told, .stop, rfl⟩
  | .ask question after, _, _, run => by
    cases run with
    | ask run =>
      rcases runs_bind run with ⟨told, one, same⟩ | ⟨value, first, rest, rfl, one, two⟩
      · exact .inl ⟨told, .ask one, same⟩
      · exact .inr ⟨value, _ :: first, rest, rfl, .ask one, two⟩

def kinds (log : Log) : List Kind := log.filterMap (kind ·.question)

/-- In each run: of the questions that are asked once these alone, in this order; nothing with a
body goes out. -/
def Mute (steps : List Kind) (flow : Flow α) : Prop :=
  ∀ log result, Runs flow log result → (kinds log).Sublist steps ∧ log.filter posts = []

/-- The same, but for one request with a body. -/
def Posts (steps : List Kind) (flow : Flow α) : Prop :=
  ∀ log result, Runs flow log result → (kinds log).Sublist steps ∧ Spare log

theorem Mute.weaken (mute : Mute steps flow) (more : steps.Sublist all) : Mute all flow :=
  fun log result run => (mute log result run).imp (·.trans more) id

theorem Posts.weaken (posts_ : Posts steps flow) (more : steps.Sublist all) : Posts all flow :=
  fun log result run => (posts_ log result run).imp (·.trans more) id

theorem mute_pure {value : α} : Mute steps (pure value : Flow α) := fun _ _ run => by
  cases run
  exact ⟨List.nil_sublist _, rfl⟩

theorem mute_stop {told : Told} : Mute steps (.stop told : Flow α) := fun _ _ run => by
  cases run
  exact ⟨List.nil_sublist _, rfl⟩

theorem mute_put {question : Ask} (quiet : ∀ answer, posts ⟨question, answer⟩ = false)
    (inside : (kind question).toList.Sublist steps) : Mute steps (Flow.put question) :=
  fun _ _ run => by
    cases run with
    | @ask _ _ answer _ _ run =>
      cases run
      refine ⟨?_, by simp [quiet answer]⟩
      rw [kinds]
      cases is : kind question with
      | none => simp [is]
      | some one =>
        rw [is] at inside
        simpa [is] using inside

theorem mute_bind (one : Mute steps flow) (two : ∀ value, Mute others (next value))
    (both : (steps ++ others).Sublist all) : Mute all (flow >>= next) := by
  intro log result run
  rcases runs_bind run with ⟨told, run, -⟩ | ⟨value, first, rest, rfl, run, run'⟩
  · obtain ⟨some_, none_⟩ := one _ _ run
    exact ⟨(some_.trans (List.sublist_append_left _ _)).trans both, none_⟩
  · obtain ⟨some₁, none₁⟩ := one _ _ run
    obtain ⟨some₂, none₂⟩ := two value _ _ run'
    rw [kinds, List.filterMap_append, List.filter_append, none₁, none₂]
    exact ⟨(some₁.append some₂).trans both, rfl⟩

/-- Of what goes out with a body alone. -/
theorem spare_same {one two : Log} (spare : Spare one)
    (same : one.filter posts = two.filter posts) : Spare two := by
  rw [Spare] at spare ⊢
  rwa [← same]

theorem spare_none {log : Log} (none_ : log.filter posts = []) : Spare log := by
  rw [Spare, none_]
  exact ⟨⟨⟨.empty, none, none, 0⟩, fun _ bad => by cases bad⟩, by simp, fun _ bad => by cases bad⟩

theorem Mute.posts (mute : Mute steps flow) : Posts steps flow :=
  fun log result run => (mute log result run).imp id spare_none

theorem posts_behind (one : Mute steps flow) (two : ∀ value, Posts others (next value))
    (both : (steps ++ others).Sublist all) : Posts all (flow >>= next) := by
  intro log result run
  rcases runs_bind run with ⟨told, run, -⟩ | ⟨value, first, rest, rfl, run, run'⟩
  · obtain ⟨some_, none_⟩ := one _ _ run
    exact ⟨(some_.trans (List.sublist_append_left _ _)).trans both, spare_none none_⟩
  · obtain ⟨some₁, none₁⟩ := one _ _ run
    obtain ⟨some₂, spare⟩ := two value _ _ run'
    rw [kinds, List.filterMap_append]
    exact ⟨(some₁.append some₂).trans both, spare_same spare (by simp [none₁])⟩

theorem posts_before (one : Posts steps flow) (two : ∀ value, Mute others (next value))
    (both : (steps ++ others).Sublist all) : Posts all (flow >>= next) := by
  intro log result run
  rcases runs_bind run with ⟨told, run, -⟩ | ⟨value, first, rest, rfl, run, run'⟩
  · obtain ⟨some_, spare⟩ := one _ _ run
    exact ⟨(some_.trans (List.sublist_append_left _ _)).trans both, spare⟩
  · obtain ⟨some₁, spare⟩ := one _ _ run
    obtain ⟨some₂, none₂⟩ := two value _ _ run'
    rw [kinds, List.filterMap_append]
    exact ⟨(some₁.append some₂).trans both, spare_same spare (by simp [none₂])⟩

/-! ## What is sent -/

variable {service : Service}

theorem sent_body {request : Request} {run : Sent} (sent : Curl.sent service request = some run) :
    run.body = request.body := (sent_sends sent).body

/-- These requests side by side: one question, or none. -/
theorem sending_runs {requests : List Request} {log : Log} {result : Except Told (List Heard)}
    (run : Runs (sending service requests) log result) : log = [] ∨ ∃ runs ends,
      requests.mapM (Curl.sent service) = some runs ∧ log = [⟨.send runs, ends⟩] ∧
        result = .ok (hear service requests ends) := by
  rw [sending] at run
  split at run
  · rename_i runs same
    rcases runs_bind run with ⟨told, bad, -⟩ | ⟨ends, first, rest, rfl, one, two⟩
    · cases bad with
      | ask bad => cases bad
    · cases two
      cases one with
      | ask one =>
        cases one
        exact .inr ⟨runs, ends, same, rfl, rfl⟩
  · cases run
    exact .inl rfl

theorem sending_mute {requests : List Request} (none_ : ∀ request ∈ requests, request.body = none) :
    Mute [] (sending service requests) := fun _ _ run => by
  rcases sending_runs run with rfl | ⟨runs, ends, same, rfl, -⟩
  · exact ⟨.slnil, rfl⟩
  · refine ⟨.slnil, ?_⟩
    have quiet : runs.any (·.body.isSome) = false := List.any_eq_false.mpr fun one inside => by
      obtain ⟨request, member, sent⟩ := mapM_mem same one inside
      simp [sent_body sent, none_ request member]
    simp [posts, quiet]

theorem exchange_mute : ∀ (pauses : List Nat) (requests : List Request),
    (∀ request ∈ requests, request.body = none) → Mute [] (exchange service pauses requests)
  | [], _, none_ => sending_mute none_
  | pause :: pauses, requests, none_ => by
    rw [exchange]
    refine mute_bind (sending_mute none_) (others := []) (fun heard => ?_) .slnil
    dsimp only
    split
    · exact mute_pure
    · refine mute_bind (mute_put (steps := []) (fun _ => rfl) .slnil) (others := []) (fun _ => ?_)
        .slnil
      refine mute_bind (exchange_mute pauses _ fun request inside => ?_) (others := [])
        (fun _ => mute_pure) .slnil
      obtain ⟨pair, there, rfl⟩ := List.mem_map.mp inside
      exact none_ _ (List.of_mem_zip (List.mem_filter.mp there).1).1

theorem ask_mute {request : Request} (none_ : request.body = none) :
    Mute [] (Fvapi.Client.ask service request) := by
  rw [Fvapi.Client.ask]
  exact mute_bind (exchange_mute _ _ (by simpa using none_)) (others := []) (fun _ => mute_pure)
    .slnil

/-- What the program takes for a reason to ask again leaves nothing on record. -/
theorem again_fruitless {request : Request}
    (route : request.route = .lookup ∨ request.route = .check)
    {runs : List Sent} {ended : Ended} {rest : List Ended}
    (again : (Heard.read service request ended).again request = true) :
    Fruitless ⟨.send runs, ended :: rest⟩ := by
  refine ⟨ended, rfl, ?_⟩
  cases heard : Heard.read service request ended with
  | lost exit why =>
    rw [heard, Heard.again] at again
    simp only [route, ↓reduceIte] at again
    have is : exit = ended.exit ∨ exit = 0 := by
      rw [Heard.read] at heard
      split at heard
      · cases heard
      · split at heard
        · cases heard
          exact .inl rfl
        · dsimp only at heard
          split at heard
          · cases heard
            exact .inr rfl
          · split at heard
            · cases heard
              exact .inr rfl
            · split at heard
              · cases heard
              · cases heard
              · split at heard <;> cases heard
    rcases is with rfl | rfl
    · simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at again
      exact again.imp id .inl
    · exact absurd again (by decide)
  | answer status response =>
    have replied := read_answer heard
    rw [heard, Heard.again.eq_def] at again
    dsimp only at again
    split at again
    · rename_i same
      cases same
    · rename_i same
      cases same
    · rename_i answer same
      cases same
      refine .inr (.inr ⟨request.route, ?_⟩)
      cases response with
      | bytes => cases again
      | json value =>
        refine ⟨value, replied, ?_⟩
        simp only [Heard.error?, show ¬ (503 : Nat) < 400 by decide, ↓reduceIte,
          Option.any_some] at again
        have word := of_decide_eq_true again
        have apart : ¬ "" = "busy" := by decide
        cases there : value.get? "error" with
        | none =>
          rw [there] at word
          exact absurd word apart
        | some child =>
          rw [there] at word
          cases child with
          | str text =>
            cases word
            rfl
          | null | bool | int | arr | obj => exact absurd word apart
    · cases again
  | proxy status =>
    rw [heard, Heard.again] at again
    simp [route] at again
  | bad | long | unsupported =>
    rw [heard] at again
    cases again

/-- One run of curl goes out alone, so often at most, each time but the last without a trace. -/
structure Sparing (run : Sent) (most : Nat) (log : Log) : Prop where
  none_ : kinds log = []
  same : ∀ one ∈ log.filter posts, one.question = .send [run]
  count : (log.filter posts).length ≤ most
  before : ∀ one ∈ (log.filter posts).dropLast, Fruitless one

theorem Sparing.nil {run : Sent} {most : Nat} : Sparing run most [] :=
  ⟨rfl, fun _ bad => (by cases bad), Nat.zero_le _, fun _ bad => by cases bad⟩

theorem filter_send {run : Sent} (body : run.body.isSome) {ends : List Ended} {log : Log} :
    (⟨.send [run], ends⟩ :: log : Log).filter posts = ⟨.send [run], ends⟩ :: log.filter posts :=
  List.filter_cons_of_pos (by simp [posts, body])

theorem Sparing.one {run : Sent} (body : run.body.isSome) {ends : List Ended} {most : Nat} :
    Sparing run (most + 1) [⟨.send [run], ends⟩] := by
  have all := filter_send body (ends := ends) (log := [])
  rw [List.filter_nil] at all
  exact {
    none_ := rfl
    same := fun one inside => by
      rw [all] at inside
      rw [List.mem_singleton.mp inside]
    count := by rw [all]; simp
    before := fun one inside => by
      rw [all] at inside
      cases inside }

theorem Sparing.more {run : Sent} (body : run.body.isSome) {ends : List Ended} {pause most : Nat}
    {log : Log} (none_ : Fruitless ⟨.send [run], ends⟩) (rest : Sparing run most log) :
    Sparing run (most + 1) (⟨.send [run], ends⟩ :: ⟨.wait pause, ()⟩ :: log) := by
  have all : (⟨.send [run], ends⟩ :: ⟨.wait pause, ()⟩ :: log : Log).filter posts =
      ⟨.send [run], ends⟩ :: log.filter posts :=
    (filter_send body).trans (congrArg _ (List.filter_cons_of_neg (by simp [posts])))
  exact {
    none_ := rest.none_
    same := fun one inside => by
      rw [all] at inside
      rcases List.mem_cons.mp inside with rfl | inside
      · rfl
      · exact rest.same one inside
    count := by
      rw [all]
      exact Nat.succ_le_succ rest.count
    before := fun one inside => by
      rw [all] at inside
      cases posted : log.filter posts with
      | nil =>
        rw [posted] at inside
        cases inside
      | cons head tail =>
        rw [posted, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at inside
        rcases List.mem_cons.mp inside with rfl | inside
        · exact none_
        · exact rest.before one (posted ▸ inside) }

/-- One request with a body: as often as there are pauses + once. -/
theorem exchange_posts {request : Request}
    (route : request.route = .lookup ∨ request.route = .check) {run : Sent}
    (sent : Curl.sent service request = some run) (body : request.body.isSome) :
    ∀ (pauses : List Nat) (log : Log) (result : Except Told (List Heard)),
      Runs (exchange service pauses [request]) log result →
        Sparing run (pauses.length + 1) log := by
  have all : [request].mapM (Curl.sent service) = some [run] := by
    simp [sent]
  have body : run.body.isSome := by rw [sent_body sent]; exact body
  intro pauses
  induction pauses with
  | nil =>
    intro log result runs
    rcases sending_runs runs with rfl | ⟨runs, ends, same, rfl, -⟩
    · exact .nil
    · cases all.symm.trans same
      exact .one body
  | cons pause pauses more =>
    intro log result runs
    rw [exchange] at runs
    rcases runs_bind runs with ⟨told, one, -⟩ | ⟨heard, first, rest, rfl, one, two⟩
    · rcases sending_runs one with rfl | ⟨_, _, _, _, bad⟩
      · exact .nil
      · cases bad
    · rcases sending_runs one with rfl | ⟨runs, ends, same, rfl, is⟩
      · -- Whoever sends nothing hears nothing: that way ends before.
        rw [sending, all] at one
        rcases runs_bind one with ⟨_, _, bad⟩ | ⟨_, _, _, empty, one, _⟩
        · cases bad
        · cases one with
          | ask one => cases empty
      · cases all.symm.trans same
        cases is
        dsimp only at two
        split at two
        · cases two
          exact .one body
        · rename_i some_
          -- One was asked, one is to go again: the same request.
          cases ends with
          | nil =>
            exact absurd (by rcases route with is | is <;> simp [hear, Heard.again, is]) some_
          | cons ended others =>
            by_cases again : (Heard.read service request ended).again request = true
            · have late : (([request].zip (hear service [request] (ended :: others))).filter
                  fun (request, heard) => heard.again request).map (·.1) = [request] := by
                simp [hear, again]
              rw [late] at two
              have none_ : Fruitless ⟨.send [run], ended :: others⟩ := again_fruitless route again
              rcases runs_bind two with ⟨told, bad, -⟩ | ⟨_, waited, later, rfl, wait, again_⟩
              · cases bad with
                | ask bad => cases bad
              · cases wait with
                | ask wait =>
                  cases wait
                  rcases runs_bind again_ with ⟨told, last, -⟩ | ⟨_, log, _, rfl, last, end_⟩
                  · exact .more body none_ (more _ _ last)
                  · cases end_
                    rw [List.append_nil]
                    exact .more body none_ (more _ _ last)
            · exact absurd (by simp [hear, again]) some_

theorem ask_posts {request : Request} (route : request.route = .lookup ∨ request.route = .check)
    (body : request.body.isSome) : Posts [] (Fvapi.Client.ask service request) := by
  rw [Fvapi.Client.ask]
  refine posts_before (steps := []) (fun log result run => ?_) (others := []) (fun _ => mute_pure)
    .slnil
  cases sent : Curl.sent service request with
  | none =>
    have empty : log = [] := by
      have stops : exchange service [1, 2] [request] = .stop (.refused "internal"
          "a request holds a character that curl would read as its own") := by
        rw [exchange, sending]
        simp only [List.mapM_cons, sent]
        rfl
      rw [stops] at run
      cases run
      rfl
    subst empty
    exact ⟨.slnil, spare_none rfl⟩
  | some one =>
    obtain ⟨none_, same, count, before⟩ := exchange_posts route sent body [1, 2] log result run
    exact ⟨none_ ▸ .slnil, ⟨one, same⟩, count, before⟩

end FvapiProof.Client
