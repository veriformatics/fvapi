import FvapiProof.Client.Command
import FvapiProof.Client.Objects
import FvapiProof.Client.Settings
import FvapiProof.Client.Weigh

/-! The re-check step by step (contract U9 D2-D9): what a judgement without a cause rests on. -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes Bundle)
open Fvapi.Verify (Profile)
open Fvapi.Client FvapiSpec.Client

variable {hash : Bytes → String} {args : List String} {now : Log} {service : Service}

/-! ## The comparator's configuration, nanoda's axioms -/

theorem print_canonical (value : Fvapi.Json.Value) :
    Fvapi.Json.print value = ⟨(FvapiSpec.Json.canonical value).toArray⟩ := by
  refine ByteArray.ext (Array.toList_inj.mp ?_)
  exact FvapiProof.Json.print_exact value

theorem line_canonical (value : Fvapi.Json.Value) :
    Helper.line value = ⟨(FvapiSpec.Json.canonical value ++ [10]).toArray⟩ := by
  rw [Helper.line, print_canonical]
  refine ByteArray.ext (Array.toList_inj.mp ?_)
  simp [ByteArray.push]

theorem comparing_line (name : String) (permitted : List String) :
    Helper.line (Helper.configuration name permitted) = comparing name permitted :=
  line_canonical _

theorem declared_says {permitted : List String} : ∀ text ∈ declared permitted, text = "propext" ∨
    ∃ one ∈ permitted, text = one ∨ ∃ name : Lean.Name,
      Lean.Syntax.decodeNameLit ("`" ++ one) = some name ∧
        text = name.toString (escape := false) := by
  intro text inside
  rcases List.mem_append.mp (List.mem_eraseDups.mp inside) with inside | inside
  · obtain ⟨one, member, rfl⟩ := List.mem_map.mp inside
    refine .inr ⟨one, member, ?_⟩
    rw [bareName]
    cases read_ : readName one with
    | none => exact .inl rfl
    | some name => exact .inr ⟨name, (readName_says read_).1, rfl⟩
  · exact .inl (List.mem_singleton.mp inside)

/-! ## The last steps -/

theorem kept_copy {checks : Checks} {whole : String × Nat} (kept_ : kept checks whole = true)
    {profile : Profile} {runs : List Fvapi.Verify.KernelResult}
    (convinces : Convinces profile checks runs) : checks.copy = some whole := by
  obtain ⟨attempts, pass, covered, missing, kernels, -⟩ := convinces.kernels
  rw [kept, kernels] at kept_
  exact of_decide_eq_true kept_

/-- What a judgement asks for. -/
def Judging (profile : Profile) (release : String) : Ask → Prop
  | .sums | .now => True
  | .check order => order.profile = profile ∧ order.release = release
  | _ => False

/-- What it comes to behind the log `now`: without a cause a trial that holds; a cause that says
no to the theorem iff a checker of this very export said that no. -/
structure Judgement (now : Log) (profile : Profile) (release name : String)
    (permitted : List String) (whole : String × Nat) (start : Judged) (ready : Ready)
    (first : Ready → Log) (log : Log) (judged : Judged) : Prop where
  clear : judged.causes = [] → ∃ trial : Trial, trial.name = name ∧
    trial.permitted = permitted ∧ trial.profile = profile ∧ trial.release = release ∧
    trial.whole = whole ∧ trial.Holds log first judged.kernels ∧ trial.Report judged ∧
    judged.modules = trial.made.modules ∧ judged.said = start.said ∧
    judged.statement = start.statement ∧ judged.borrowed = start.borrowed
  noes : ready.made.toOption.isSome → ready.problems = [] → ready.causes = [] →
    ∃ more, log = now ++ more ∧ (judged.causes = [] → more.length = 4) ∧
      ∀ word ∈ noes, word ∈ judged.causes ↔ ∃ order checks,
        ⟨.check order, checks⟩ ∈ more ∧ order.profile = profile ∧ order.sha256 = whole.1 ∧
          Denies profile checks word

/-- Behind the challenge + the look at the host (`ready`): the run's last four steps, + what no
cause rests on. -/
theorem judging_goes {profile : Profile} {jobs : Option Nat} {release name : String}
    {permitted : List String} {whole : String × Nat} {start : Judged} {ready : Ready}
    {first : Ready → Log} {earlier : Log} (steps : now = earlier ++ first ready)
    (rule : FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)))
    (named : start.name = some name) (whole_ : start.whole = some whole)
    (profile_ : start.profile = some (profile.id, "sha256:" ++ profile.comparator.sha256)) :
    Goes (Judging profile release) now
      (judging profile jobs release name permitted whole start ready) now
      (Judgement now profile release name permitted whole start ready first) := by
  -- An end before the checkers were asked, with a word that says nothing of the theorem.
  have quiet : ∀ {more : Log} {word : String}, word ∉ noes →
      (∀ one ∈ more, ∀ order, one.question ≠ .check order) → ∀ one ∈ noes, one ∈ [word] ↔
        ∃ order checks, ⟨.check order, checks⟩ ∈ more ∧ order.profile = profile ∧
          order.sha256 = whole.1 ∧ Denies profile checks one := fun no none_ one among =>
    ⟨fun same => absurd (List.mem_singleton.mp same ▸ among) no,
      fun ⟨order, _, there, _⟩ => absurd rfl (none_ _ there order)⟩
  rw [judging]
  dsimp only
  split
  · exact goes_stop .refl trivial
  · rename_i cause why unmade
    refine goes_pure .refl ⟨fun bad => ?_, fun made => ?_⟩
    · cases eraseDups_none.mp bad
    · rw [unmade] at made
      cases made
  · rename_i made same
    generalize found : (if ready.problems.isEmpty = true ∨ ready.causes ≠ [] then ready.causes
      else ["profile_mismatch"]).eraseDups = hindered
    split
    · rename_i none_
      rw [List.isEmpty_iff.mp none_] at found
      have found := eraseDups_none.mp found
      have free : ready.problems = [] ∧ ready.causes = [] := by
        split at found
        · rename_i either
          exact ⟨either.elim List.isEmpty_iff.mp fun bad => absurd found bad, found⟩
        · cases found
      split
      · rename_i fine
        refine goes_put (question := .sums) trivial .refl fun before grown => ?_
        split
        · rename_i challenge canary sums
          split
          · rename_i orders
            split
            · rename_i there
              refine goes_put (question := .check _) ⟨rfl, rfl⟩ grown fun checks grown => ?_
              refine goes_put (question := .sums) trivial grown fun after grown => ?_
              refine goes_put (question := .now) trivial grown fun time grown => ?_
              refine goes_pure grown ⟨fun none_ => ?_, fun _ _ _ =>
                ⟨_, by simp only [List.append_assoc]; rfl, fun _ => rfl, fun word one =>
                  ((weighs profile checks _ rule).2 word one).trans ⟨fun denies =>
                    ⟨_, checks, .tail _ (.head _), rfl, rfl, denies⟩, ?_⟩⟩⟩
              case refine_2 =>
                rintro ⟨order, other, there, -, -, denies⟩
                rcases there with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩
                exact denies
              dsimp only at none_
              obtain ⟨unchanged, convinces⟩ := (weighs profile checks _ rule).1.mp none_
              obtain ⟨again, kept_⟩ := Bool.and_eq_true_iff.mp unchanged
              cases of_decide_eq_true again
              refine ⟨{
                name
                release
                profile
                permitted
                made
                whole
                sums := before
                order := _
                checks
                time }, rfl, rfl, rfl, rfl, rfl, {
                rule
                made := ⟨fine.1, (readName_says fine.2.1).1, fun text inside =>
                  List.contains_iff_mem.mp (List.all_eq_true.mp fine.2.2 text inside)⟩
                last := ⟨earlier, ready, by
                  simp only [steps, List.append_assoc]
                  rfl, free.1, free.2, same⟩
                sums := ⟨there, ?_, ?_, ?_⟩
                order := ⟨rfl, rfl, rfl, declared_says⟩
                copy := kept_copy kept_ convinces
                checkers := convinces }, {
                name := named
                permitted := rfl
                whole := whole_
                challenge := ?_
                profile := profile_
                time := rfl }, rfl, rfl, rfl, rfl⟩
              · exact Option.isSome_iff_exists.mpr ⟨challenge, congrArg Prod.fst sums⟩
              · exact Option.isSome_iff_exists.mpr ⟨canary, congrArg Prod.snd sums⟩
              · rw [orders, comparing_line, comparing_line, fine.1]
              · have first : before.challenge = some challenge := congrArg Prod.fst sums
                dsimp only
                rw [first]
                rfl
            · exact goes_pure grown ⟨fun bad => (by cases bad), fun _ _ _ =>
                ⟨_, rfl, fun bad => (by cases bad), quiet (by decide) (by simp)⟩⟩
          · exact goes_pure grown ⟨fun bad => (by cases bad), fun _ _ _ =>
              ⟨_, rfl, fun bad => (by cases bad), quiet (by decide) (by simp)⟩⟩
        · exact goes_pure grown ⟨fun bad => (by cases bad), fun _ _ _ =>
            ⟨_, rfl, fun bad => (by cases bad), quiet (by decide) (by simp)⟩⟩
      · exact goes_pure .refl ⟨fun bad => (by cases bad), fun _ _ _ =>
          ⟨[], (List.append_nil _).symm, fun bad => (by cases bad),
            quiet (by decide) (by simp)⟩⟩
    · rename_i some_
      refine goes_pure .refl ⟨fun bad => absurd (List.isEmpty_iff.mpr bad) some_,
        fun _ problems causes => ?_⟩
      rw [problems, causes] at found
      exact absurd (List.isEmpty_iff.mpr found.symm) some_

/-- The answers behind the challenge are as they should be. -/
def Agreeable (whole : String × Nat) (sums : Sums) : Exchange → Prop
  | ⟨.sums, answer⟩ => answer = sums
  | ⟨.check order, checks⟩ =>
    (∃ runs, Convinces order.profile checks runs) ∧ checks.copy = some whole
  | _ => True

/-- Where the world does its part there is no cause. -/
theorem judging_yields {profile : Profile} {jobs : Option Nat} {release name : String}
    {permitted : List String} {whole : String × Nat} {start : Judged} {made : Made} {sums : Sums}
    (rule : FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)))
    (spelled : readName name = some name.toName) (named : made.name = name)
    (permits : ∀ text ∈ made.permitted, text ∈ permitted) (whole_ : sums.whole = some whole)
    (challenge : sums.challenge.isSome) (canary : sums.canary.isSome)
    (orders : sums.orders = (some (comparing made.name made.permitted),
      some (comparing made.canary made.permitted))) :
    After (judging profile jobs release name permitted whole start ⟨.ok made, [], []⟩) now
      fun log result => (∀ one ∈ log, one ∈ now ∨ Agreeable whole sums one) →
        (∀ one ∈ now, ∀ order, one.question ≠ .sums ∧ one.question ≠ .check order) →
          ∃ judged, result = .ok judged ∧ judged.causes = [] := by
  obtain ⟨challenge_, challenge⟩ := Option.isSome_iff_exists.mp challenge
  obtain ⟨canary_, canary⟩ := Option.isSome_iff_exists.mp canary
  rw [judging]
  dsimp only
  rw [ite_eq_left (show ([] : List Fvapi.Verify.Problem).isEmpty = true ∨
    ([] : List String) ≠ [] from .inl rfl)]
  simp only [List.eraseDups_nil, List.isEmpty_nil, ↓reduceIte]
  rw [ite_eq_left ⟨named, spelled, List.all_eq_true.mpr fun text inside =>
    List.contains_iff_mem.mpr (permits text inside)⟩]
  refine after_step.mpr fun before => ?_
  -- Once the answers are the good ones the way is one.
  by_cases first : before = sums
  · subst first
    simp only [challenge, canary, comparing_line, orders, whole_, ↓reduceIte]
    refine after_step.mpr fun checks => after_step.mpr fun after => after_step.mpr fun time =>
      after_pure.mpr fun all apart => ⟨_, rfl, ?_⟩
    have good : ∀ one : Exchange, one ∈ now ++ [⟨.sums, before⟩] ++ [⟨.check _, checks⟩] ++
        [⟨.sums, after⟩] ++ [⟨.now, time⟩] → one ∉ now → Agreeable whole before one :=
      fun one inside no => (all one inside).resolve_left no
    have checked := good ⟨.check _, checks⟩ (by simp) fun inside => (apart _ inside _).2 rfl
    have last := good ⟨.sums, after⟩ (by simp) fun inside =>
      (apart _ inside ⟨profile, release, [], "", none⟩).1 rfl
    cases (show after = before from last)
    obtain ⟨⟨runs, convinces⟩, copy⟩ := checked
    refine (weighs profile checks _ rule).1.mpr ⟨?_, ?_⟩
    · rw [decide_eq_true rfl, Bool.true_and, kept]
      split
      · exact decide_eq_true copy
      · rfl
    · show Convinces profile checks (runsOf profile checks)
      rw [← runs_told rule convinces]
      exact convinces
  · -- Another answer of the first look is none of the good ones.
    have bad : ∀ {log : Log}, (⟨.sums, before⟩ : Exchange) ∈ log →
        (∀ one ∈ log, one ∈ now ∨ Agreeable whole sums one) →
        (∀ one ∈ now, ∀ order, one.question ≠ .sums ∧ one.question ≠ .check order) → False :=
      fun inside all apart => (all _ inside).elim
        (fun here => (apart _ here ⟨profile, release, [], "", none⟩).1 rfl) fun same => first same
    refine after_grows fun log result more all apart =>
      (bad (more (List.mem_append_right _ (.head _))) all apart).elim

/-- So with the caller's own installation, profile + axioms. -/
theorem judging_leads {profile : Profile} {jobs : Option Nat} {release name : String}
    {permitted : List String} {whole : String × Nat} {start : Judged} {ready : Ready}
    {said : Options} {command : String} {others : List String} {earlier : Log} {laid : Exchange}
    {stated : Ready → Exchange} (clean : Clean hash args service now)
    (line : Line args command said others)
    (steps : now = earlier ++ [laid, stated ready]) (installed : Installed now release)
    (chosen : Chosen hash now said profile)
    (rule : FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)))
    (permits : Permitted said permitted) (named : start.name = some name)
    (whole_ : start.whole = some whole)
    (profile_ : start.profile = some (profile.id, "sha256:" ++ profile.comparator.sha256)) :
    Leads hash args service now (judging profile jobs release name permitted whole start ready)
      fun log judged => judged.causes = [] → ∃ trial : Trial, trial.name = name ∧
        trial.permitted = permitted ∧ trial.profile = profile ∧ trial.release = release ∧
        trial.whole = whole ∧ trial.Stands hash log said laid stated judged.kernels ∧
        trial.Report judged ∧ judged.modules = trial.made.modules ∧ judged.said = start.said ∧
        judged.statement = start.statement ∧ judged.borrowed = start.borrowed := by
  refine after_mono (judging_goes (jobs := jobs) (first := fun ready => [laid, stated ready]) steps
    rule named whole_ profile_) fun log result ⟨grown, holds⟩ => ?_
  have inside : now ⊆ log := by
    obtain ⟨more, rfl, -⟩ := grown
    exact List.subset_append_left _ _
  refine ⟨by obtain ⟨more, rfl, -⟩ := grown; exact List.prefix_append .., clean.steady
    (fun before inside question asked => ?_) grown, ?_⟩
  · cases question with
    | sums | now => trivial
    | check order =>
      obtain ⟨rfl, rfl⟩ := asked
      exact ⟨Installed.mono installed inside, command, said, others, line,
        Chosen.mono chosen inside⟩
    | _ => cases asked
  · cases result with
    | error => exact holds
    | ok judged =>
      intro none_
      obtain ⟨trial, name_, permitted_, profile_', release_, whole_', stands, rest⟩ :=
        holds.clear none_
      exact ⟨trial, name_, permitted_, profile_', release_, whole_', {
        toHolds := stands
        release := release_ ▸ Installed.mono installed inside
        profile := profile_' ▸ Chosen.mono chosen inside
        permitted := permitted_ ▸ permits }, rest⟩

/-! ## The target, its export -/

theorem target_says {manifest : Fvapi.Bundle.Manifest} {digest : String}
    {target : Fvapi.Json.Value} {place : Nat}
    (found : target? manifest digest = some (target, place)) :
    (∃ all, manifest.entry.get? "targets" = some (.arr all) ∧ all[place]? = some target) ∧
    (FvapiSpec.Bundle.targets manifest.entry)[place]? = some
      [textAt target "spec_id", digest, textAt target "module", textAt target "declaration"] ∧
    ∀ earlier < place, ((FvapiSpec.Bundle.targets manifest.entry).map (·[1]?))[earlier]? ≠
      some (some digest) := by
  have same : FvapiSpec.Bundle.targets manifest.entry = (targetsOf manifest.entry).map
      fun target => [textAt target "spec_id", textAt target "statement_digest",
        textAt target "module", textAt target "declaration"] := rfl
  rw [target?] at found
  obtain ⟨fits, at_, short, there, before⟩ := List.find?_eq_some_iff_getElem.mp found
  rw [List.getElem_zipIdx, Nat.zero_add] at there
  cases there
  rw [List.length_zipIdx] at short
  dsimp only at fits
  refine ⟨?_, ?_, fun earlier less bad => ?_⟩
  · cases all : (manifest.entry.get? "targets").bind Fvapi.Json.Value.asArr? with
    | none =>
      rw [targetsOf, all] at short
      cases short
    | some items =>
      obtain ⟨value, there, array⟩ := Option.bind_eq_some_iff.mp all
      cases value <;> cases array
      refine ⟨items, there, ?_⟩
      have same : targetsOf manifest.entry = items := by rw [targetsOf, all]; rfl
      simp only [same, List.getElem?_eq_getElem (same ▸ short)]
  · rw [same, List.getElem?_map, List.getElem?_eq_getElem short, Option.map_some,
      beq_iff_eq.mp fits]
  · have no := before earlier (by omega)
    rw [List.getElem_zipIdx] at no
    rw [same, List.map_map, List.getElem?_map,
      List.getElem?_eq_getElem (Nat.lt_trans less short), Option.map_some] at bad
    have equal : textAt (targetsOf manifest.entry)[earlier] "statement_digest" = digest := by
      simpa using bad
    simp [equal] at no

theorem piece_names {manifest : Fvapi.Bundle.Manifest} (fine : FvapiSpec.Bundle.Fine manifest)
    {each : Fvapi.Bundle.Export} (member : each ∈ manifest.exports) :
    ∀ piece ∈ each.pieces, Sha256 piece := by
  have there : (FvapiSpec.Bundle.value manifest).get? "exports" =
      some (.arr (manifest.exports.map Fvapi.Bundle.Manifest.exportValue)) := by
    rw [← FvapiProof.Bundle.value_same, Fvapi.Bundle.Manifest.value, FvapiProof.Bundle.get_object]
    rfl
  have all := FvapiProof.Bundle.items_shape (FvapiProof.Bundle.fields_shape
    (FvapiProof.Bundle.record_shape fine.shape)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) there)
  have own := FvapiProof.Bundle.fields_shape
    (FvapiProof.Bundle.record_shape (all _ (List.mem_map_of_mem member)))
    (.tail _ (.tail _ (.head _))) (child := .arr (each.pieces.map .str))
    (by rw [Fvapi.Bundle.Manifest.exportValue, FvapiProof.Bundle.get_object]; rfl)
  exact fun piece inside => FvapiProof.Bundle.items_shape own _ (List.mem_map_of_mem inside)

/-! ## The export in its place -/

/-- What puts it there + tells its sum. -/
def Laid (borrowed : Option String) (pieces : List String) (whole : String × Nat) : Exchange :=
  match borrowed with
  | none => ⟨.join pieces, some whole⟩
  | some path => ⟨.borrow path, .ok whole⟩

theorem laid_leads {settings : Settings} {sha256 : String} {each : Fvapi.Bundle.Export}
    {borrowed : Option String} (clean : Clean hash args service now)
    (asked : ∃ variables, ⟨.environment, variables⟩ ∈ now) (serves : Serves service now settings)
    (online : borrowed = none → Online args)
    (his : ∀ path, borrowed = some path → ∃ said others, Line args "verify" said others ∧
      said.lookup "--export" = some path)
    (names : ∀ piece ∈ each.pieces, Sha256 piece)
    (proper : ∀ piece ∈ each.pieces, Proper hash args now (Request.piece sha256 piece)) :
    Leads hash args service now (laid hash settings sha256 each borrowed) fun log got =>
      ∀ whole, got = .ok whole → (borrowed = none → whole = (each.sha256, each.bytes)) ∧
        ∃ before, log = before ++ [Laid borrowed each.pieces whole] := by
  cases borrowed with
  | none =>
    rw [laid]
    refine leads_bind ((exported_does (online rfl) serves names proper).leads clean asked)
      fun log got more clean joined => ?_
    cases got with
    | error why => exact leads_pure clean fun _ bad => by cases bad
    | ok sum =>
      dsimp only
      split
      · rename_i same
        refine leads_pure clean fun whole is => ?_
        cases is
        exact ⟨fun _ => rfl, by simpa only [Laid, same] using joined sum rfl⟩
      · exact leads_pure clean fun _ bad => by cases bad
  | some path =>
    rw [laid]
    refine leads_put (his path rfl) clean fun answer clean => ?_
    cases answer with
    | ok whole =>
      refine leads_pure clean fun one is => ?_
      cases is
      exact ⟨fun bad => (by cases bad), now, rfl⟩
    | error => exact leads_stop clean trivial

/-! ## One statement against one bundle -/

/-- The caller's side of it is his, by the log. -/
structure Owns (log : Log) (said : Options) (own : Own) : Prop where
  file : said.lookup "--challenge" = some own.challenge.file
  permitted : Permitted said own.challenge.axioms
  stated : ⟨.state own.challenge.file (said.lookup "--theorem") own.release, .ok own.stated⟩ ∈ log
  release : Installed log own.release

theorem export_verifies {said : Options} {command path : String} {others : List String}
    (line : Line args command said others) (there : said.lookup "--export" = some path) :
    command = "verify" := by
  obtain ⟨words, -, means⟩ := line
  have inside := words_known means there
  rw [options.eq_def, flags.eq_def] at inside
  split at inside
  · simp at inside
  · simp at inside
  · rfl
  · simp at inside
  · split at inside <;> simp at inside

/-- The option `--export` is of `verify` alone. -/
theorem no_export {said : Options} {command : String} {others : List String}
    (line : Line args command said others) (other : command ≠ "verify") :
    said.lookup "--export" = none := by
  cases there : said.lookup "--export" with
  | none => rfl
  | some path => exact absurd (export_verifies line there) other

theorem verifying_leads {settings : Settings} {bundle : Bundle} {archive : Bytes} {own : Own}
    {said : Options} {variables : Variables} {command : String} {others : List String}
    (clean : Clean hash args service now) (line : Line args command said others)
    (known : Known hash service now (said.lookup "--profile") settings variables)
    (owns : Owns now said own)
    (whole : FvapiSpec.Bundle.Whole hash bundle)
    (text : archive.data.toList = FvapiSpec.Bundle.archive (FvapiSpec.Bundle.content bundle))
    (here : (∃ answer, Learnt args now answer ∧
      FvapiSpec.Bundle.Refers hash archive bundle answer) ∨ ∃ said, Folded args now said archive) :
    Leads hash args service now
      (verifying hash settings bundle (hash archive) own (said.lookup "--export"))
      fun log judged => judged.causes = [] → ∃ case : Case, case.archive = archive ∧
        case.bundle = bundle ∧ case.Stands hash log said judged.kernels ∧
          case.Report hash said judged := by
  have asked : ∃ variables, ⟨.environment, variables⟩ ∈ now := ⟨_, known.there⟩
  rw [verifying]
  dsimp only
  split
  · rename_i target place found
    split
    · rename_i proof proved
      split
      · rename_i each exported_
        have member : each ∈ bundle.manifest.exports := List.mem_of_getElem? exported_
        have names := piece_names whole.manifest member
        refine leads_bind (laid_leads clean asked known.serves (fun none_ => ⟨_, _, _, line, none_⟩)
          (fun path there => ?_) names (fun piece inside => .piece whole text here member inside))
            fun log got more clean laid_ => ?_
        · cases export_verifies line there
          exact ⟨said, others, line, there⟩
        · cases got with
          | error why => exact leads_pure clean fun bad => by cases bad
          | ok whole_ =>
            obtain ⟨own_, before, same⟩ := laid_ _ rfl
            have installed := Installed.mono owns.release more.subset
            have chosen := (known.mono more.subset).profile.chosen (more.subset known.there)
            refine leads_put ⟨installed, command, said, others, line, chosen⟩ clean
              fun ready clean => ?_
            have again := List.subset_append_left log [⟨.ready {
              name := textAt target "declaration"
              axioms := if (said.lookup "--export").isSome then none else some each.axioms
              permitted := own.challenge.axioms
              targets := settings.profile.comparatorTargets
              paths := bundle.manifest.files.map (·.path) } settings.profile own.release, ready⟩]
            refine (judging_leads (stated := (⟨.ready {
                name := textAt target "declaration"
                axioms := if (said.lookup "--export").isSome then none else some each.axioms
                permitted := own.challenge.axioms
                targets := settings.profile.comparatorTargets
                paths := bundle.manifest.files.map (·.path) } settings.profile own.release, ·⟩))
              clean line (by rw [same, List.append_assoc]; rfl) (Installed.mono installed again)
              (Chosen.mono chosen again) known.runs owns.permitted rfl rfl rfl).mono
                fun last judged more' stands none_ => ?_
            obtain ⟨trial, name_, permitted_, profile_, release_, whole_', stands, report, modules,
              said_, statement, borrowed⟩ := stands none_
            obtain ⟨targets, listed, first⟩ := target_says found
            have inside : now ⊆ last := fun one h => more'.subset (again (more.subset h))
            obtain ⟨_, _, _, _, made, _, sums, order, checks, time⟩ := trial
            dsimp only at name_ permitted_ profile_ release_ whole_'
            subst name_ permitted_ profile_ release_ whole_'
            refine ⟨{
              file := own.challenge.file
              stated := own.stated
              archive
              bundle
              place
              each
              wanted := _
              trial := ⟨_, _, _, _, made, _, sums, order, checks, time⟩ }, rfl, rfl, {
                statement := ⟨owns.file, inside owns.stated⟩
                bundle := whole
                text
                target := ⟨⟨_, _, listed⟩, first⟩
                each := ⟨proof, proved, exported_⟩
                wanted := ⟨rfl, rfl, rfl, rfl, rfl⟩
                whole := own_
                trial := stands
              }, {
                trial := report
                statement
                modules
                borrowed
                said := by
                  obtain ⟨all, there, at_⟩ := targets
                  exact ⟨all, target, proof, there, at_, proved, said_⟩
              }⟩
      · exact leads_pure clean fun bad => by cases bad
    · exact leads_pure clean fun bad => by cases bad
  · exact leads_pure clean fun bad => by cases bad

end FvapiProof.Client
