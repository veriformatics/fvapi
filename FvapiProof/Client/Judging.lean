import FvapiProof.Client.Command
import FvapiProof.Client.Objects
import FvapiProof.Client.Settings
import FvapiProof.Client.Weigh

/-! The re-check step by step (contract U9 D2-D9): what a judgement without a cause rests on. -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes Bundle)
open Fvapi.Verify (Profile)
open Fvapi.Client FvapiSpec.Client

variable {hash : Bytes → String} {args : List String} {now : Log}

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

/-- Nothing was found against the statement: the run's last five steps + what they gave. -/
structure Sound (profile : Profile) (release : String) (wanted : Wanted)
    (whole : String × Nat) (start : Judged) (now log : Log) (judged : Judged)
    (made : Made) (sums : Sums) (order : Order) (checks : Checks) (time : Nat) : Prop where
  steps : ∃ ready, log = now ++ [⟨.ready wanted profile release, ready⟩, ⟨.sums, sums⟩,
      ⟨.check order, checks⟩, ⟨.sums, sums⟩, ⟨.now, time⟩] ∧
    ready.problems = [] ∧ ready.causes = [] ∧ ready.made = .ok made
  same : made.name = wanted.name ∧ readName wanted.name = some wanted.name.toName ∧
    ∀ text ∈ made.permitted, text ∈ wanted.permitted
  there : sums.whole = some whole ∧ sums.canary.isSome ∧
    sums.orders = (some (comparing made.name made.permitted),
      some (comparing made.canary made.permitted))
  asked : order.profile = profile ∧ order.release = release ∧
    order.axioms = declared made.permitted ∧ order.sha256 = whole.1
  copy : checks.copy = some whole
  convinces : Convinces profile checks (runsOf profile checks)
  told : ∃ challenge words, sums.challenge = some challenge ∧ judged = { start with
    permitted := made.permitted
    modules := made.modules
    causes := []
    kernels := runsOf profile checks
    atMs := time
    challenge := some challenge.1
    diagnostics := words }

theorem kept_copy {checks : Checks} {whole : String × Nat} (kept_ : kept checks whole = true)
    {profile : Profile} {runs : List Fvapi.Verify.KernelResult}
    (convinces : Convinces profile checks runs) : checks.copy = some whole := by
  obtain ⟨attempts, pass, covered, missing, kernels, -⟩ := convinces.kernels
  rw [kept, kernels] at kept_
  exact of_decide_eq_true kept_

theorem judging_leads {profile : Profile} {jobs : Option Nat} {release : String} {wanted : Wanted}
    {whole : String × Nat} {start : Judged}
    (rule : FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)))
    (clean : Clean hash args now)
    (mine : Installed now release ∧ ∃ command said others, Line args command said others ∧
      Chosen hash now said profile) :
    Leads hash args now (judging profile jobs release wanted whole start) fun log judged =>
      judged.causes = [] → ∃ made sums order checks time, Sound profile release wanted
        whole start now log judged made sums order checks time := by
  rw [judging]
  refine leads_put mine clean fun ready clean => ?_
  dsimp only
  split
  · exact leads_stop clean trivial
  · refine leads_pure clean fun bad => ?_
    cases eraseDups_none.mp bad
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
        refine leads_put trivial clean fun before clean => ?_
        split
        · rename_i challenge canary sums
          split
          · rename_i orders
            split
            · rename_i there
              have mine' : Allowed hash args (now ++ [⟨.ready wanted profile release, ready⟩] ++
                  [⟨.sums, before⟩]) (.check {
                  profile
                  release
                  axioms := declared made.permitted
                  sha256 := whole.1
                  jobs }) := by
                obtain ⟨installed, command, said, others, line, chosen⟩ := mine
                have inside : now ⊆ now ++ [⟨.ready wanted profile release, ready⟩] ++
                    [⟨.sums, before⟩] := fun one member => by simp [member]
                exact ⟨Installed.mono installed inside, command, said, others, line,
                  Chosen.mono chosen inside⟩
              refine leads_put mine' clean fun checks clean => ?_
              refine leads_put trivial clean fun after clean => ?_
              refine leads_put trivial clean fun time clean => ?_
              refine leads_pure clean fun none_ => ?_
              dsimp only at none_
              obtain ⟨unchanged, convinces⟩ := (weighs profile checks _ rule).mp none_
              obtain ⟨again, kept_⟩ := Bool.and_eq_true_iff.mp unchanged
              cases of_decide_eq_true again
              refine ⟨made, _, _, checks, time, ⟨ready, by
                simp only [List.append_assoc]
                rfl, free.1, free.2, same⟩, ⟨fine.1, fine.2.1, fun text inside => ?_⟩,
                ⟨there, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, kept_copy kept_ convinces, convinces,
                challenge, (weigh profile checks
                  (Decidable.decide (before = before) && kept checks whole)).2.2, ?_, ?_⟩
              · exact List.contains_iff_mem.mp (List.all_eq_true.mp fine.2.2 text inside)
              · exact Option.isSome_iff_exists.mpr ⟨canary, congrArg Prod.snd sums⟩
              · rw [orders, comparing_line, comparing_line]
              · exact congrArg Prod.fst sums
              · rw [none_]
                rfl
            · exact leads_pure clean fun bad => by cases bad
          · exact leads_pure clean fun bad => by cases bad
        · exact leads_pure clean fun bad => by cases bad
      · exact leads_pure clean fun bad => by cases bad
    · rename_i some_
      exact leads_pure clean fun bad => absurd (List.isEmpty_iff.mpr bad) some_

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
    {borrowed : Option String} (clean : Clean hash args now)
    (asked : ∃ variables, ⟨.environment, variables⟩ ∈ now) (serves : Serves now settings)
    (online : borrowed = none → Online args)
    (his : ∀ path, borrowed = some path → ∃ said others, Line args "verify" said others ∧
      said.lookup "--export" = some path)
    (names : ∀ piece ∈ each.pieces, Sha256 piece)
    (proper : ∀ piece ∈ each.pieces, Proper hash args now (Request.piece sha256 piece)) :
    Leads hash args now (laid hash settings sha256 each borrowed) fun log got =>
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
  rw [options.eq_def] at inside
  split at inside
  · simp at inside
  · simp at inside
  · rfl
  · cases inside

theorem verifying_leads {settings : Settings} {bundle : Bundle} {archive : Bytes} {own : Own}
    {said : Options} {variables : Variables} {command : String} {others : List String}
    (clean : Clean hash args now) (line : Line args command said others)
    (known : Known hash now (said.lookup "--profile") settings variables) (owns : Owns now said own)
    (whole : FvapiSpec.Bundle.Whole hash bundle)
    (text : archive.data.toList = FvapiSpec.Bundle.archive (FvapiSpec.Bundle.content bundle))
    (here : Brought hash now archive bundle ∨ ∃ said, Folded args now said archive) :
    Leads hash args now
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
            refine (judging_leads known.runs clean ⟨Installed.mono owns.release more.subset,
              command, said, others, line, (known.mono more.subset).profile.chosen
                (more.subset known.there)⟩).mono fun last judged more' sound none_ => ?_
            obtain ⟨made, sums, order, checks, time, sound⟩ := sound none_
            obtain ⟨ready, steps, problems, causes, made_⟩ := sound.steps
            obtain ⟨challenge, words, challenge_, told⟩ := sound.told
            obtain ⟨targets, listed, first⟩ := target_says found
            have inside : now ⊆ last := (more.trans more').subset
            refine ⟨{
              file := own.challenge.file
              release := own.release
              stated := own.stated
              archive
              bundle
              place
              name := textAt target "declaration"
              each
              profile := settings.profile
              wanted := _
              made
              whole := whole_
              sums
              order
              checks
              time }, rfl, rfl, {
                statement := ⟨owns.file, inside owns.stated⟩
                release := Installed.mono owns.release inside
                bundle := whole
                text
                target := ⟨⟨_, _, listed⟩, first⟩
                each := ⟨proof, proved, exported_⟩
                profile := ⟨(known.mono inside).profile.chosen (inside known.there), known.runs⟩
                wanted := ⟨rfl, owns.permitted, rfl, rfl, rfl⟩
                made := ⟨sound.same.1, (readName_says sound.same.2.1).1, sound.same.2.2⟩
                whole := own_
                last := ⟨before, ready, by rw [steps, same]; simp [Case.laid, Laid]; rfl, problems,
                  causes, made_⟩
                sums := ⟨sound.there.1, by rw [challenge_]; rfl, sound.there.2.1, by
                  rw [sound.there.2.2, sound.same.1]⟩
                order := ⟨sound.asked.1, sound.asked.2.1, sound.asked.2.2.2, by
                  rw [sound.asked.2.2.1]
                  exact declared_says⟩
                copy := sound.copy
                checkers := by rw [told]; exact sound.convinces
              }, {
                statement := by rw [told]
                name := by rw [told]
                permitted := by rw [told]
                modules := by rw [told]
                whole := by rw [told]
                borrowed := by rw [told]
                challenge := by rw [told, challenge_]; rfl
                profile := by rw [told]
                time := by rw [told]
                said := by
                  obtain ⟨all, there, at_⟩ := targets
                  exact ⟨all, target, proof, there, at_, proved, by rw [told]; rfl⟩
              }⟩
      · exact leads_pure clean fun bad => by cases bad
    · exact leads_pure clean fun bad => by cases bad
  · exact leads_pure clean fun bad => by cases bad

end FvapiProof.Client
