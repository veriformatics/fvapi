import FvapiProof.Client.Run
import FvapiProof.Client.Steps

/-! The program's parts, step by step: `Once`, `Spare` (contract U9 B5, D; U10 H10). -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes Bundle Export)
open Fvapi.Json (Value)
open Fvapi.Client FvapiSpec.Client

variable {α : Type} {hash : Bytes → String} {settings : Settings} {service : Service}

/-! ## Objects -/

theorem needs_mute : Mute [] settings.needs := by
  rw [Settings.needs]
  split
  · exact mute_pure
  · exact mute_stop

theorem cleared_mute {sha256 : String} {kept : Option Bytes} : Mute [] (cleared sha256 kept) := by
  rw [cleared]
  split
  · exact mute_put (fun _ => rfl) .slnil
  · exact mute_pure

theorem archive_mute {promised short : Bool} {sha256 : String} {fits : Bytes → Bool} :
    Mute [] (archive settings promised sha256 fits short) := by
  rw [archive]
  refine mute_bind (mute_put (steps := []) (fun _ => rfl) .slnil) (others := []) (fun kept => ?_)
    .slnil
  split
  · exact mute_pure
  · refine mute_bind cleared_mute (others := []) (fun _ => ?_) .slnil
    refine mute_bind needs_mute (others := []) (fun _ => ?_) .slnil
    refine mute_bind (ask_mute rfl) (others := []) (fun _ => ?_) .slnil
    split
    · exact mute_bind (mute_put (steps := []) (fun _ => rfl) .slnil) (others := [])
        (fun _ => mute_pure) .slnil
    · exact mute_pure
    · exact mute_stop

theorem opened_mute {sha256 : String} {agrees : Bytes → Bundle → Bool}
    {got : Except String Bytes} : Mute [] (opened hash sha256 agrees got) := by
  have gone : ∀ {why : String}, Mute [] (do
      Flow.put (.forget sha256)
      return (.error why : Except String (Bundle × String))) := fun {_} =>
    mute_bind (mute_put (steps := []) (fun _ => rfl) .slnil) (others := []) (fun _ => mute_pure)
      .slnil
  rw [opened.eq_def]
  split
  · exact mute_pure
  · split
    · exact gone
    · split
      · exact mute_pure
      · exact gone

theorem offered_mute {answer : Value} {agrees : Bytes → Bundle → Bool} :
    Mute [] (offered hash settings answer agrees) := by
  rw [offered]
  exact mute_bind archive_mute (others := []) (fun _ => opened_mute) .slnil

theorem absent_mute {each : Export} : ∀ {places : List Nat}, Mute [] (absent hash each places)
  | [] => mute_pure
  | place :: places => by
    rw [absent]
    refine mute_bind (mute_put (steps := []) (fun _ => rfl) .slnil) (others := []) (fun _ => ?_)
      .slnil
    split
    · exact absent_mute
    · exact mute_bind cleared_mute (others := []) (fun _ => mute_bind absent_mute (others := [])
        (fun _ => mute_pure) .slnil) .slnil

theorem keepAll_mute : ∀ {given : List (String × Given)}, Mute [] (keepAll given)
  | [] => mute_pure
  | (sha256, .whole bytes) :: rest => by
    rw [keepAll]
    exact mute_bind (mute_put (steps := []) (fun _ => rfl) .slnil) (others := [])
      (fun _ => keepAll_mute) .slnil
  | (_, .lacking _) :: rest | (_, .ended _) :: rest => by
    rw [keepAll]
    · exact mute_bind keepAll_mute (others := []) (fun _ => mute_pure) .slnil
    · intro bytes same
      cases same

theorem fetchPieces_mute {sha256 : String} {each : Export} : ∀ {batches : List (List Nat)},
    Mute [] (fetchPieces hash service sha256 each batches)
  | [] => mute_pure
  | batch :: batches => by
    rw [fetchPieces]
    dsimp only
    refine mute_bind (exchange_mute _ _ fun request inside => ?_) (others := []) (fun _ => ?_)
      .slnil
    · obtain ⟨place, -, rfl⟩ := List.mem_map.mp inside
      rfl
    · refine mute_bind keepAll_mute (others := []) (fun _ => ?_) .slnil
      split
      · exact fetchPieces_mute
      · exact mute_stop
      · exact mute_pure
      · exact mute_pure

theorem gathered_mute {sha256 : String} {each : Export} :
    Mute [] (gathered hash settings sha256 each) := by
  rw [gathered]
  refine mute_bind absent_mute (others := []) (fun _ => ?_) .slnil
  split
  · exact mute_pure
  · exact mute_bind needs_mute (others := []) (fun _ => fetchPieces_mute) .slnil

/-! ## The re-check -/

theorem laid_mute {sha256 : String} {each : Export} {borrowed : Option String} :
    Mute [.whole] (laid hash settings sha256 each borrowed) := by
  cases borrowed with
  | none =>
    rw [laid]
    refine mute_bind (steps := [.whole]) (others := []) ?_ (fun _ => ?_) (List.Sublist.refl _)
    · rw [exported]
      refine mute_bind gathered_mute (others := [.whole]) (fun _ => ?_) (List.Sublist.refl _)
      split
      · exact mute_pure
      · exact mute_bind (mute_put (steps := [.whole]) (fun _ => rfl) (List.Sublist.refl _))
          (others := []) (fun _ => mute_pure) (List.Sublist.refl _)
    · split
      · exact mute_pure
      · split <;> exact mute_pure
  | some path =>
    rw [laid]
    refine mute_bind (mute_put (steps := [.whole]) (fun _ => rfl) (List.Sublist.refl _))
      (others := []) (fun _ => ?_) (List.Sublist.refl _)
    split
    · exact mute_pure
    · exact mute_stop

/-- The installation is asked for here where the settings do not name one. -/
def here (settings : Settings) : List Kind :=
  if settings.release.isSome then [] else [.installation]

theorem installed_mute : Mute (here settings) (installed settings) := by
  rw [installed, here]
  cases settings.release with
  | some release => exact mute_pure
  | none =>
    refine mute_bind (mute_put (steps := [.installation]) (fun _ => rfl) (List.Sublist.refl _))
      (others := []) (fun _ => ?_) (List.Sublist.refl _)
    split
    · exact mute_pure
    · exact mute_stop

theorem judging_mute {profile : Fvapi.Verify.Profile} {jobs : Option Nat} {release name : String}
    {permitted : List String} {whole : String × Nat} {start : Judged}
    {ready : Fvapi.Client.Ready} :
    Mute [.checks] (judging profile jobs release name permitted whole start ready) := by
  rw [judging]
  dsimp only
  split
  · exact mute_stop
  · exact mute_pure
  · generalize (if ready.problems.isEmpty = true ∨ ready.causes ≠ [] then ready.causes
      else ["profile_mismatch"]).eraseDups = hindered
    split
    · split
      · refine mute_bind (mute_put (steps := []) (question := .sums) (fun _ => rfl) .slnil)
          (others := [.checks]) (fun _ => ?_) (List.Sublist.refl _)
        split
        · split
          · split
            · refine mute_bind (mute_put (steps := [.checks]) (fun _ => rfl) (List.Sublist.refl _))
                (others := []) (fun _ => ?_) (List.Sublist.refl _)
              refine mute_bind (mute_put (steps := []) (question := .sums) (fun _ => rfl) .slnil)
                (others := []) (fun _ => ?_) .slnil
              exact mute_bind (mute_put (steps := []) (question := .now) (fun _ => rfl) .slnil)
                (others := []) (fun _ => mute_pure) .slnil
            · exact mute_pure
          · exact mute_pure
        · exact mute_pure
      · exact mute_pure
    · exact mute_pure

theorem verifying_mute {bundle : Bundle} {sha256 : String} {own : Own} {borrowed : Option String} :
    Mute [.whole, .challenge, .checks] (verifying hash settings bundle sha256 own borrowed) := by
  rw [verifying]
  dsimp only
  split
  · split
    · split
      · refine mute_bind laid_mute (others := [.challenge, .checks]) (fun _ => ?_)
          (List.Sublist.refl _)
        split
        · exact mute_pure
        · exact mute_bind (mute_put (steps := [.challenge]) (fun _ => rfl) (List.Sublist.refl _))
            (others := [.checks]) (fun _ => judging_mute) (List.Sublist.refl _)
      · exact mute_pure
    · exact mute_pure
  · exact mute_pure

/-! ## The commands -/

theorem stating_mute {challenge : Challenge} :
    Mute (here settings ++ [.statement]) (stating settings challenge) := by
  rw [stating]
  refine mute_bind installed_mute (others := [.statement]) (fun _ => ?_) (List.Sublist.refl _)
  refine mute_bind (mute_put (steps := [.statement]) (fun _ => rfl) (List.Sublist.refl _))
    (others := []) (fun _ => ?_) (List.Sublist.refl _)
  split
  · exact mute_pure
  · exact mute_stop

theorem lookup_posts {keys : List (String × String)} {challenge : Option Challenge} :
    Posts (here settings ++ [.statement, .whole, .challenge, .checks])
      (lookup hash settings keys challenge) := by
  rw [lookup]
  refine posts_behind needs_mute (others := here settings ++ [.statement, .whole, .challenge,
    .checks]) (fun _ => ?_) (List.Sublist.refl _)
  refine posts_behind (steps := here settings ++ [.statement])
    (others := [.whole, .challenge, .checks]) ?_ (fun own => ?_) (by simp)
  · cases challenge with
    | none => exact mute_pure
    | some challenge =>
      exact mute_bind stating_mute (others := []) (fun _ => mute_pure) (by simp)
  · dsimp only
    refine posts_before (ask_posts (.inl rfl) rfl) (others := [.whole, .challenge, .checks])
      (fun heard => ?_) (List.Sublist.refl _)
    split
    · refine mute_bind offered_mute (others := [.whole, .challenge, .checks]) (fun _ => ?_)
        (List.Sublist.refl _)
      split
      · exact mute_pure
      · split
        · exact mute_pure
        · exact mute_bind verifying_mute (others := []) (fun _ => mute_pure) (List.Sublist.refl _)
    · split
      · exact mute_pure
      · exact mute_stop
    · exact mute_stop

theorem named_mute {what : String} {revision : Option Nat} :
    Mute [] (Fvapi.Client.named hash settings what revision) := by
  rw [Fvapi.Client.named]
  split
  · exact mute_bind archive_mute (others := []) (fun _ => opened_mute) .slnil
  · refine mute_bind (steps := []) ?_ (others := []) (fun _ => offered_mute) .slnil
    rw [shown]
    refine mute_bind needs_mute (others := []) (fun _ => ?_) .slnil
    refine mute_bind (ask_mute rfl) (others := []) (fun _ => ?_) .slnil
    split
    · split
      · exact mute_pure
      · exact mute_stop
    · exact mute_stop

theorem fetch_mute {what folder : String} {revision : Option Nat} :
    Mute [.unpacked] (fetch hash settings what revision folder) := by
  rw [fetch]
  refine mute_bind (mute_put (steps := []) (fun _ => rfl) .slnil) (others := [.unpacked])
    (fun _ => ?_) (List.Sublist.refl _)
  split
  · refine mute_bind named_mute (others := [.unpacked]) (fun _ => ?_) (List.Sublist.refl _)
    split
    · exact mute_pure
    · refine mute_bind (mute_put (steps := [.unpacked]) (fun _ => rfl) (List.Sublist.refl _))
        (others := []) (fun _ => ?_) (List.Sublist.refl _)
      split
      · exact mute_stop
      · exact mute_pure
  · exact mute_stop

theorem packed_mute {folder : String} : Mute [.manifest, .files] (packed hash folder) := by
  rw [packed]
  refine mute_bind (mute_put (steps := [.manifest]) (fun _ => rfl) (List.Sublist.refl _))
    (others := [.files]) (fun _ => ?_) (List.Sublist.refl _)
  split
  · exact mute_stop
  · exact mute_stop
  · split
    · split
      · refine mute_bind (mute_put (steps := [.files]) (fun _ => rfl) (List.Sublist.refl _))
          (others := []) (fun _ => ?_) (List.Sublist.refl _)
        split
        · exact mute_pure
        · dsimp only
          split <;> exact mute_pure
      · exact mute_pure
    · split
      · dsimp only
        split
        · exact mute_stop
        · exact mute_pure
      · exact mute_pure

theorem verify_mute {folder : String} {challenge : Challenge} {borrowed : Option String} :
    Mute ([.manifest, .files] ++ (here settings ++ [.statement, .whole, .challenge, .checks]))
      (verify hash settings folder challenge borrowed) := by
  rw [verify]
  refine mute_bind packed_mute (fun _ => ?_) (List.Sublist.refl _)
  split
  · exact mute_pure
  · refine mute_bind stating_mute (others := [.whole, .challenge, .checks]) (fun _ => ?_) (by simp)
    exact mute_bind verifying_mute (others := []) (fun _ => mute_pure) (List.Sublist.refl _)

theorem rechecking_mute {release : String} {axioms : List String} {one : Checking} {input : Bytes}
    {answer : Value} {verdict : FvapiKit.Verdict} {sha256 : String} :
    Mute [.checker, .whole, .challenge, .checks]
      (rechecking hash settings release axioms one input answer verdict sha256) := by
  rw [rechecking]
  dsimp only
  refine mute_bind offered_mute (others := [.checker, .whole, .challenge, .checks]) (fun _ => ?_)
    (List.Sublist.refl _)
  split
  · exact mute_pure
  · split
    · exact mute_pure
    · refine mute_bind gathered_mute (others := [.checker, .whole, .challenge, .checks])
        (fun _ => ?_) (List.Sublist.refl _)
      split
      · exact mute_pure
      · refine mute_bind (mute_put (steps := [.checker]) (fun _ => rfl) (List.Sublist.refl _))
          (others := [.whole, .challenge, .checks]) (fun _ => ?_) (List.Sublist.refl _)
        split
        · refine mute_bind (steps := [.whole]) (others := [.challenge, .checks]) ?_ (fun _ => ?_)
            (List.Sublist.refl _)
          · rw [laidCertificate]
            refine mute_bind archive_mute (others := [.whole]) (fun _ => ?_) (List.Sublist.refl _)
            split
            · exact mute_pure
            · refine mute_bind (mute_put (steps := [.whole]) (fun _ => rfl) (List.Sublist.refl _))
                (others := []) (fun _ => ?_) (List.Sublist.refl _)
              split <;> exact mute_pure
          · split
            · exact mute_pure
            · refine mute_bind (mute_put (steps := [.challenge]) (fun _ => rfl)
                (List.Sublist.refl _)) (others := [.checks]) (fun _ => ?_) (List.Sublist.refl _)
              exact mute_bind judging_mute (others := []) (fun _ => mute_pure) (List.Sublist.refl _)
        · exact mute_pure

theorem check_posts {one : Checking} :
    Posts (here settings ++ [.input, .checker, .whole, .challenge, .checks])
      (check hash settings one) := by
  rw [check]
  refine posts_behind needs_mute (others := here settings ++ [.input, .checker, .whole, .challenge,
    .checks]) (fun _ => ?_) (List.Sublist.refl _)
  refine posts_behind (steps := here settings) ?_ (fun own => ?_) (List.Sublist.refl _)
  · cases one.axioms with
    | none => exact mute_pure
    | some axioms =>
      exact mute_bind installed_mute (others := []) (fun _ => mute_pure) (by simp)
  · refine posts_behind (steps := [.input]) (others := [.checker, .whole, .challenge, .checks]) ?_
      (fun input => ?_) (List.Sublist.refl _)
    · rw [inputOf]
      refine mute_bind (mute_put (steps := [.input]) (fun _ => rfl) (List.Sublist.refl _))
        (others := []) (fun _ => ?_) (List.Sublist.refl _)
      split
      · exact mute_stop
      · exact mute_stop
      · split
        · exact mute_stop
        · exact mute_pure
    · refine posts_before (ask_posts (.inr rfl) rfl) (others := [.checker, .whole, .challenge,
        .checks]) (fun heard => ?_) (List.Sublist.refl _)
      dsimp only
      split
      · split
        · split
          · split
            · exact mute_pure
            · split
              · exact mute_pure
              · split
                · exact mute_pure
                · exact mute_bind rechecking_mute (others := []) (fun _ => mute_pure)
                    (List.Sublist.refl _)
          · exact mute_stop
        · exact mute_stop
      · exact mute_stop

/-! ## The settings, the whole program -/

theorem file_mute {variables : Variables} {asked : Option (String × String)} {name : String} :
    Mute [] (Settings.file variables asked name) := by
  rw [Settings.file.eq_def]
  split
  · refine mute_bind (mute_put (steps := []) (fun _ => rfl) .slnil) (others := []) (fun _ => ?_)
      .slnil
    split
    · exact mute_pure
    · exact mute_stop
    · exact mute_stop
  · split
    · dsimp only
      refine mute_bind (mute_put (steps := []) (fun _ => rfl) .slnil) (others := []) (fun _ => ?_)
        .slnil
      split
      · exact mute_pure
      · exact mute_pure
      · exact mute_stop
    · exact mute_pure

/-- As `Mute`, by how the run ends. -/
def Fit (steps : Except Told α → List Kind) (flow : Flow α) : Prop :=
  ∀ log result, Runs flow log result → (kinds log).Sublist (steps result) ∧ log.filter posts = []

theorem fit_behind {β : Type} {flow : Flow α} {next : α → Flow β}
    {steps : Except Told β → List Kind} (one : Mute [] flow)
    (two : ∀ value, Fit steps (next value)) : Fit steps (flow >>= next) := by
  intro log result run
  rcases runs_bind run with ⟨told, run, -⟩ | ⟨value, first, rest, rfl, run, run'⟩
  · obtain ⟨some_, none_⟩ := one _ _ run
    exact ⟨some_.trans (List.nil_sublist _), none_⟩
  · obtain ⟨some₁, none₁⟩ := one _ _ run
    obtain ⟨some₂, none₂⟩ := two value _ _ run'
    rw [kinds, List.filterMap_append, List.filter_append, none₁, none₂]
    exact ⟨some₁.append some₂, rfl⟩

/-- The installation is asked for with the settings where they name one. -/
def named_ : Except Told Settings → List Kind
  | .ok settings => if settings.release.isSome then [.installation] else []
  | .error _ => [.installation]

/-- The rest of the settings, behind his variables. -/
def reading_ (hash : Bytes → String) (option : Option String) (variables : Variables) :
    Flow Settings := do
  let origin ← Settings.findOrigin variables
  let key ← Settings.findKey variables
  let authority ← Settings.findAuthority variables
  let profile ← Settings.findProfile hash variables option
  let some cache := variables.lookup "FVAPI_CACHE" <|>
      Settings.below variables "XDG_CACHE_HOME" "/.cache/fvapi"
    | .stop (.usage "FVAPI_CACHE is not set, and neither is HOME")
  let jobs ← Settings.findJobs variables
  let release ← Settings.findRelease variables
  return {
    service := do
      let origin ← origin
      let key ← key
      return { origin, key, authority }
    profile, cache, release, jobs }

theorem findProfile_mute {variables : Variables} {option : Option String} :
    Mute [] (Settings.findProfile hash variables option) := by
  rw [Settings.findProfile]
  -- The text of the profile stays out of the kernel's way.
  obtain ⟨own, same⟩ : ∃ own,
      Settings.readProfile hash .service Settings.builtProfile.toUTF8 = own := ⟨_, rfl⟩
  rw [same]
  clear same
  refine mute_bind file_mute (others := []) (fun _ => ?_) .slnil
  split
  · split
    · exact mute_stop
    · exact mute_pure
  · split
    · exact mute_stop
    · exact mute_pure

theorem reading_fit {option : Option String} {variables : Variables} :
    Fit named_ (reading_ hash option variables) := by
  rw [reading_]
  refine fit_behind ?_ fun origin => fit_behind ?_ fun key => fit_behind ?_ fun authority =>
    fit_behind ?_ fun profile => ?_
  · rw [Settings.findOrigin]
    refine mute_bind (steps := []) (others := []) ?_ (fun _ => ?_) .slnil
    · rw [Settings.address]
      split
      · exact mute_pure
      · refine mute_bind file_mute (others := []) (fun _ => ?_) .slnil
        split <;> exact mute_pure
    · split
      · exact mute_pure
      · split
        · exact mute_stop
        · exact mute_pure
  · rw [Settings.findKey]
    refine mute_bind file_mute (others := []) (fun _ => ?_) .slnil
    split
    · exact mute_pure
    · split
      · exact mute_stop
      · exact mute_pure
  · rw [Settings.findAuthority]
    refine mute_bind file_mute (others := []) (fun _ => ?_) .slnil
    split
    · exact mute_pure
    · split
      · exact mute_stop
      · exact mute_pure
  · exact findProfile_mute
  · split
    · refine fit_behind ?_ fun jobs log result run => ?_
      · rw [Settings.findJobs]
        split
        · exact mute_pure
        · split
          · exact mute_stop
          · exact mute_pure
      · rw [Settings.findRelease] at run
        split at run
        · cases run
          exact ⟨.slnil, rfl⟩
        · cases run with
          | @ask _ _ answer _ _ run =>
            cases answer with
            | ok release =>
              cases run
              exact ⟨List.Sublist.refl _, rfl⟩
            | error why =>
              cases run
              exact ⟨List.Sublist.refl _, rfl⟩
    · intro log result run
      cases run
      exact ⟨List.nil_sublist _, rfl⟩

theorem read_marks {option : Option String} {log : Log} {result : Except Told Settings}
    (run : Runs (Settings.read hash option) log result) :
    (kinds log).Sublist (.variables :: named_ result) ∧ log.filter posts = [] := by
  cases run with
  | @ask _ _ variables _ _ run =>
    obtain ⟨some_, none_⟩ := reading_fit (option := option) (variables := variables) _ _ run
    exact ⟨some_.cons_cons _, none_⟩

theorem program_once {args : List String} {log : Log} {result : Except Told Told}
    (run : Runs (program hash args) log result) : Once log ∧ Spare log := by
  rw [program] at run
  split at run
  · cases run
    exact ⟨List.nodup_nil, spare_none rfl⟩
  · rename_i command profile _
    rcases runs_bind run with ⟨told, one, -⟩ | ⟨settings, first, rest, rfl, one, run⟩
    · obtain ⟨some_, none_⟩ := read_marks one
      exact ⟨some_.nodup (by rw [named_]; decide), spare_none none_⟩
    · obtain ⟨some_, none_⟩ := read_marks one
      -- What each command asks behind the settings.
      have all : ∃ steps, (.variables :: named_ (.ok settings) ++ (.cache :: steps)).Nodup ∧
          Posts (.cache :: steps) (do
            match ← Flow.put (.start settings.cache) with
            | .error why => .stop (.usage s!"FVAPI_CACHE: the cache cannot be there: {why}")
            | .ok () => match command with
              | .lookup keys challenge => lookup hash settings keys challenge
              | .fetch what revision folder => fetch hash settings what revision folder
              | .verify folder challenge borrowed => verify hash settings folder challenge borrowed
              | .check one => check hash settings one) := by
        have behind : ∀ {steps : List Kind} {next : Flow Told}, Posts steps next →
            Posts (.cache :: steps) (do
              match ← Flow.put (.start settings.cache) with
              | .error why => .stop (.usage s!"FVAPI_CACHE: the cache cannot be there: {why}")
              | .ok () => next) := fun {steps next} posts_ => by
          refine posts_behind (mute_put (steps := [.cache]) (fun _ => rfl) (List.Sublist.refl _))
            (others := steps) (fun _ => ?_) (List.Sublist.refl _)
          split
          · exact mute_stop.posts
          · exact posts_
        cases command with
        | lookup keys challenge =>
          refine ⟨_, ?_, behind lookup_posts⟩
          rw [named_, here]
          cases settings.release.isSome <;> decide
        | fetch what revision folder =>
          refine ⟨_, ?_, behind fetch_mute.posts⟩
          rw [named_]
          cases settings.release.isSome <;> decide
        | verify folder challenge borrowed =>
          refine ⟨_, ?_, behind verify_mute.posts⟩
          rw [named_, here]
          cases settings.release.isSome <;> decide
        | check one =>
          refine ⟨_, ?_, behind check_posts⟩
          rw [named_, here]
          cases settings.release.isSome <;> decide
      obtain ⟨steps, once, posts_⟩ := all
      obtain ⟨some', spare⟩ := posts_ _ _ run
      refine ⟨?_, spare_same spare (by simp [none_])⟩
      rw [Once, List.filterMap_append]
      exact (some_.append some').nodup once

end FvapiProof.Client
