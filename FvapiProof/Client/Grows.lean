import FvapiProof.Client.Runs

/-! A longer log says all that a shorter one says: a whole program goes on, step by step, from what
its log knows by then. -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes)
open Fvapi.Client FvapiSpec.Client

variable {first second : Log} {hash : Bytes → String} {args : List String}

/-! ## What stays true -/

theorem Holds.mono {variables : Variables} {setting name : String} {found : Option Bytes}
    (holds : Holds first variables setting name found) (inside : first ⊆ second) :
    Holds second variables setting name found := by
  cases found with
  | none => exact ⟨holds.1, fun path there => inside (holds.2 path there)⟩
  | some bytes =>
    obtain ⟨path, there, member⟩ := holds
    exact ⟨path, there, inside member⟩

theorem Set.mono {service : Service} (set : Set first service) (inside : first ⊆ second) :
    Set second service where
  address := set.address
  key := set.key
  own := by
    obtain ⟨variables, there, ⟨slash, member, url⟩, ⟨bytes, key, same⟩, authority⟩ := set.own
    refine ⟨variables, inside there, ⟨slash, member, ?_⟩, ⟨bytes, Holds.mono key inside, same⟩,
      Holds.mono authority inside⟩
    cases asked : variables.lookup "FVAPI_URL" with
    | some text => simpa only [asked] using url
    | none =>
      simp only [asked] at url ⊢
      obtain ⟨bytes, holds, same⟩ := url
      exact ⟨bytes, Holds.mono holds inside, same⟩

theorem Chosen.mono {said : Options} {profile : Fvapi.Verify.Profile}
    (chosen : Chosen hash first said profile) (inside : first ⊆ second) :
    Chosen hash second said profile := by
  cases option : said.lookup "--profile" with
  | some path =>
    simp only [Chosen, option] at chosen ⊢
    obtain ⟨bytes, there, same⟩ := chosen
    exact ⟨bytes, inside there, same⟩
  | none =>
    simp only [Chosen, option] at chosen ⊢
    obtain ⟨variables, file, there, holds, same⟩ := chosen
    exact ⟨variables, file, inside there, Holds.mono holds inside, same⟩

theorem Installed.mono {release : String} (installed : Installed first release)
    (inside : first ⊆ second) : Installed second release := by
  obtain ⟨variables, there, member⟩ := installed
  exact ⟨variables, inside there, inside member⟩

theorem Keys.mono {said : Options} {keys : List (String × String)} (named : Keys first said keys)
    (inside : first ⊆ second) : Keys second said keys := by
  cases file : said.lookup "--challenge" with
  | none => simpa only [Keys, file] using named
  | some path =>
    simp only [Keys, file] at named ⊢
    obtain ⟨alone, release, stated, there, same⟩ := named
    exact ⟨alone, release, stated, inside there, same⟩

theorem Looks.mono {path : String} (looks : Looks args first path) (inside : first ⊆ second) :
    Looks args second path := by
  rcases looks with named | ⟨variables, there, setting⟩
  · exact .inl named
  · exact .inr ⟨variables, inside there, setting⟩

theorem Answers.mono {service : Service} {request : Request} {status : Nat}
    {response : Fvapi.Wire.Response} (answers : Answers first service request status response)
    (inside : first ⊆ second) : Answers second service request status response := by
  obtain ⟨runs, ends, place, run, ended, body, there, rest⟩ := answers
  exact ⟨runs, ends, place, run, ended, body, inside there, rest⟩

theorem Answered.mono {request : Request} {status : Nat} {response : Fvapi.Wire.Response}
    (answered : Answered first request status response) (inside : first ⊆ second) :
    Answered second request status response := by
  obtain ⟨service, set, answers⟩ := answered
  exact ⟨service, Set.mono set inside, Answers.mono answers inside⟩

theorem Brought.mono {archive : Bytes} {bundle : Fvapi.Bundle.Bundle}
    (brought : Brought hash first archive bundle) (inside : first ⊆ second) :
    Brought hash second archive bundle where
  named := brought.named
  came := brought.came.imp (inside ·) fun came => ⟨Answered.mono came.1 inside, inside came.2⟩
  whole := brought.whole
  text := brought.text

theorem Folded.mono {said : Options} {archive : Bytes} (folded : Folded args first said archive)
    (inside : first ⊆ second) : Folded args second said archive := by
  obtain ⟨folder, text, listed, files, line, manifest, all, same⟩ := folded
  exact ⟨folder, text, listed, files, line, inside manifest, inside all, same⟩

theorem Proper.mono {request : Request} (proper : Proper hash args first request)
    (inside : first ⊆ second) : Proper hash args second request := by
  cases proper with
  | lookup line keys some_ => exact .lookup line (Keys.mono keys inside) some_
  | entry line other ident number => exact .entry line other ident number
  | archive name whose =>
    exact .archive name (whose.imp id fun ⟨request, answer, answered, same⟩ =>
      ⟨request, answer, Answered.mono answered inside, same⟩)
  | piece whole text there each piece =>
    exact .piece whole text (there.imp (Brought.mono · inside) fun ⟨said, folded⟩ =>
      ⟨said, Folded.mono folded inside⟩) each piece

/-- Behind the question for his variables: that one is asked once. -/
theorem Allowed.mono {question : Ask} (allowed : Allowed hash args first question)
    (asked : ∃ variables, ⟨.environment, variables⟩ ∈ first) (inside : first ⊆ second) :
    Allowed hash args second question := by
  cases question with
  | environment =>
    obtain ⟨variables, there⟩ := asked
    exact absurd there (allowed variables)
  | wait | sums | now => trivial
  | text path => exact Looks.mono allowed inside
  | release | start =>
    obtain ⟨variables, there, same⟩ := allowed
    exact ⟨variables, inside there, same⟩
  | send runs =>
    exact ⟨allowed.1, fun run member =>
      let ⟨service, request, set, proper, sends⟩ := allowed.2 run member
      ⟨service, request, Set.mono set inside, Proper.mono proper inside, sends⟩⟩
  | kept | forget | keep | join | manifest | files | borrow => exact allowed
  | unpack content folder => exact ⟨allowed.1, allowed.2.1, inside allowed.2.2⟩
  | state file name release => exact ⟨Installed.mono allowed.1 inside, allowed.2⟩
  | ready | check =>
    obtain ⟨installed, command, said, others, line, chosen⟩ := allowed
    exact ⟨Installed.mono installed inside, command, said, others, line, Chosen.mono chosen inside⟩

theorem Lies.mono {name path : String} (lies : Lies first name path) (inside : first ⊆ second) :
    Lies second name path := by
  obtain ⟨cache, front, rest, there, same⟩ := lies
  exact ⟨cache, front, rest, inside there, same⟩

theorem Found.mono {said : Options} {answer entry : Fvapi.Json.Value} {path : String}
    {archive : Bytes} {bundle : Fvapi.Bundle.Bundle}
    (found : Found hash first said answer entry path archive bundle) (inside : first ⊆ second) :
    Found hash second said answer entry path archive bundle where
  answered :=
    let ⟨keys, named, answered, has⟩ := found.answered
    ⟨keys, Keys.mono named inside, Answered.mono answered inside, has⟩
  brought := Brought.mono found.brought inside
  id := found.id
  revision := found.revision
  refers := found.refers
  entry := found.entry
  path := Lies.mono found.path inside

theorem Shown.mono {said : Options} {id : String} {answer : Fvapi.Json.Value}
    (shown : Shown first said id answer) (inside : first ⊆ second) : Shown second said id answer :=
  ⟨Answered.mono shown.1 inside, shown.2⟩

/-! ## The whole program -/

/-- Each question of the log is one that what stood before it gives the right to. -/
def Clean (hash : Bytes → String) (args : List String) (log : Log) : Prop :=
  ∀ before one after, log = before ++ one :: after → Allowed hash args before one.question

theorem Clean.nil : Clean hash args [] := fun _ _ _ same => by simp at same

theorem Clean.one {question : Ask} (clean : Clean hash args first)
    (fine : Allowed hash args first question) (answer : question.Answer) :
    Clean hash args (first ++ [⟨question, answer⟩]) := by
  intro before one after same
  rcases List.append_eq_append_iff.mp same with ⟨part, rfl, rest⟩ | ⟨part, rfl, rest⟩
  · cases part with
    | nil =>
      cases rest
      rwa [List.append_nil]
    | cons => simp at rest
  · cases part with
    | nil =>
      cases rest
      rwa [List.append_nil] at fine
    | cons other part =>
      cases rest
      exact clean before one part rfl

theorem Clean.grown {base : Log} (clean : Clean hash args first) (sub : base ⊆ first)
    (asked : ∃ variables, ⟨.environment, variables⟩ ∈ base)
    (grown : Grown (Allowed hash args base) first second) : Clean hash args second := by
  obtain ⟨more, rfl, fine⟩ := grown
  intro before one after same
  rcases List.append_eq_append_iff.mp same with ⟨part, rfl, rest⟩ | ⟨part, rfl, rest⟩
  · exact Allowed.mono (fine one (by simp [rest])) asked (List.subset_append_of_subset_left _ sub)
  · cases part with
    | nil =>
      cases rest
      rw [List.append_nil] at sub
      exact Allowed.mono (fine one List.mem_cons_self) asked sub
    | cons other part =>
      cases rest
      exact clean before one part rfl

variable {α β : Type} {now : Log}

/-- How a run behind `now` is to end: each question asked by right; a value that is `F` by the whole
log, or a plain end. -/
def Ending (hash : Bytes → String) (args : List String) (now : Log) (F : Log → α → Prop) (log : Log)
    (result : Except Told α) : Prop :=
  now <+: log ∧ Clean hash args log ∧ match result with
    | .ok value => F log value
    | .error told => Plain told

/-- Every run of the flow behind `now` ends so. -/
def Leads (hash : Bytes → String) (args : List String) (now : Log) (flow : Flow α)
    (F : Log → α → Prop) : Prop := After flow now (Ending hash args now F)

theorem Does.leads {flow : Flow α} {F : Log → α → Prop}
    (does : Does (Allowed hash args now) flow F) (clean : Clean hash args now)
    (asked : ∃ variables, ⟨.environment, variables⟩ ∈ now) : Leads hash args now flow F :=
  after_mono (does now) fun log result ⟨grown, holds⟩ =>
    ⟨by obtain ⟨more, rfl, -⟩ := grown; exact List.prefix_append ..,
      clean.grown (fun _ h => h) asked grown, holds⟩

variable {F : Log → β → Prop}

theorem leads_pure {value : β} (clean : Clean hash args now) (holds : F now value) :
    Leads hash args now (pure value) F := after_pure.mpr ⟨List.prefix_rfl, clean, holds⟩

theorem leads_stop {told : Told} (clean : Clean hash args now) (plain : Plain told) :
    Leads hash args now (Flow.stop told : Flow β) F :=
  after_stop.mpr ⟨List.prefix_rfl, clean, plain⟩

theorem leads_bind {flow : Flow α} {next : α → Flow β} {M : Log → α → Prop}
    (one : Leads hash args now flow M)
    (rest : ∀ log value, now <+: log → Clean hash args log → M log value →
      Leads hash args log (next value) F) : Leads hash args now (flow >>= next) F := by
  refine after_bind.mpr (after_mono one fun log result ⟨more, clean, holds⟩ => ?_)
  cases result with
  | ok value =>
    exact after_mono (Q' := Ending hash args now F) (rest log value more clean holds)
      fun last result held => ⟨more.trans held.1, held.2⟩
  | error told => exact ⟨more, clean, holds⟩

theorem leads_put {question : Ask} {next : question.Answer → Flow β}
    (fine : Allowed hash args now question) (clean : Clean hash args now)
    (rest : ∀ answer, Clean hash args (now ++ [⟨question, answer⟩]) →
      Leads hash args (now ++ [⟨question, answer⟩]) (next answer) F) :
    Leads hash args now (Flow.put question >>= next) F :=
  after_step.mpr fun answer => after_mono (rest answer (clean.one fine answer))
    fun _ _ ⟨more, others⟩ => ⟨(List.prefix_append ..).trans more, others⟩

theorem Leads.mono {flow : Flow β} {F' : Log → β → Prop} (leads : Leads hash args now flow F)
    (weaker : ∀ log value, now <+: log → F log value → F' log value) :
    Leads hash args now flow F' :=
  after_mono leads fun log result ⟨more, clean, holds⟩ => ⟨more, clean, by
    cases result with
    | ok value => exact weaker log value more holds
    | error told => exact holds⟩

end FvapiProof.Client
