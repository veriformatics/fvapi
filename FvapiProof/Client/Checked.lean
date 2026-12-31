import FvapiProof.Client.Telling

/-! `check`: the question, the service's answer, its certificate held against the caller's own bytes
(contract U10 G). -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes Bundle Export)
open Fvapi.Json (Value)
open Fvapi.Client FvapiSpec.Client

variable {hash : Bytes → String} {args : List String} {now : Log} {settings : Settings}
  {said : Options} {variables : Variables} {service : Service}

/-! ## His bytes -/

theorem inputOf_leads {id path : String} (clean : Clean hash args service now)
    (line : Line args "check" said [id, path]) : Leads hash args service now (inputOf path)
      fun log input => ⟨.input path, .bytes input⟩ ∈ log ∧ input.size ≤ 65536 := by
  rw [inputOf]
  refine leads_put ⟨said, id, line⟩ clean fun answer clean => ?_
  split
  · exact leads_stop clean trivial
  · exact leads_stop clean trivial
  · split
    · exact leads_stop clean trivial
    · rename_i fits
      exact leads_pure clean ⟨last_mem, Nat.le_of_not_lt fits⟩

/-! ## The entry's checker -/

theorem checkerOf_says {bundle : Bundle} {spec coverage checker_ : String} {each : Export}
    (same : checkerOf bundle spec coverage = .ok (checker_, each)) :
    ownChecker bundle.manifest.entry = some [checker_, spec, coverage] ∧
    some spec ∈ (FvapiSpec.Bundle.targets bundle.manifest.entry).map (·[0]?) ∧
    ∀ place : Nat, ((FvapiSpec.Bundle.targets bundle.manifest.entry).map (·[0]?))[place]? =
      some (some spec) → ∃ proof, bundle.manifest.proofs[place]? = some proof ∧
        bundle.manifest.exports[proof.place]? = some each := by
  have targets : (FvapiSpec.Bundle.targets bundle.manifest.entry).map (·[0]?) =
      (targetsOf bundle.manifest.entry).map fun target => some (textAt target "spec_id") := by
    rw [show FvapiSpec.Bundle.targets bundle.manifest.entry = (targetsOf bundle.manifest.entry).map
      fun target => [textAt target "spec_id", textAt target "statement_digest",
        textAt target "module", textAt target "declaration"] from rfl, List.map_map]
    rfl
  rw [checkerOf] at same
  split at same
  · cases same
  · rename_i one there
    split at same
    · cases same
    · rename_i fits
      have own : textAt one "spec_id" = spec ∧ textAt one "coverage" = coverage :=
        ⟨Classical.not_not.mp fun no => fits (.inl no),
          Classical.not_not.mp fun no => fits (.inr no)⟩
      dsimp only at same
      split at same
      · rename_i place places
        split at same
        · rename_i found exported
          cases same
          have among : ∀ one, one ∈ ((targetsOf bundle.manifest.entry).zipIdx.filterMap
              fun (target, place) => if textAt target "spec_id" = spec then
                some ((bundle.manifest.proofs[place]?).map (·.place)) else none) ↔
              one = some place := by
            intro one
            rw [← List.mem_eraseDups, places, List.mem_singleton]
          refine ⟨?_, ?_, fun at_ is => ?_⟩
          · have first : ((one.get? "spec_id").bind Value.asStr?).getD "" = spec := own.1
            have second : ((one.get? "coverage").bind Value.asStr?).getD "" = coverage := own.2
            rw [ownChecker, there]
            simp only [Option.map_some, List.map_cons, List.map_nil, first, second]
            rfl
          · obtain ⟨⟨target, at_⟩, inside, is⟩ := List.mem_filterMap.mp ((among _).mpr rfl)
            dsimp only at is
            split at is
            · rename_i fine
              rw [targets]
              exact List.mem_map.mpr ⟨target, (List.mem_zipIdx' inside).2 ▸ List.getElem_mem _,
                by rw [fine]⟩
            · cases is
          · rw [targets, List.getElem?_map] at is
            obtain ⟨target, sits, fine⟩ := Option.map_eq_some_iff.mp is
            have fine := Option.some.inj fine
            have member := (among ((bundle.manifest.proofs[at_]?).map (·.place))).mp
              (List.mem_filterMap.mpr ⟨(target, at_), List.mem_zipIdx_iff_getElem?.mpr sits,
                by simp only [fine, ↓reduceIte]⟩)
            obtain ⟨proof, proved, rfl⟩ := Option.map_eq_some_iff.mp member
            exact ⟨proof, proved, exported⟩
        · cases same
      · cases same

/-! ## The certificate -/

theorem laidCertificate_leads {sha256 : String} (clean : Clean hash args service now)
    (asked : ∃ variables, ⟨.environment, variables⟩ ∈ now) (online : Online args)
    (serves : Serves service now settings) (name : Sha256 sha256)
    (proper : Proper hash args now (Request.archive sha256)) :
    Leads hash args service now (laidCertificate hash settings sha256) fun log out =>
      ∀ whole, out = .ok whole → ∃ object, hash object = sha256 ∧ Came log sha256 object ∧
        1 ≤ object.size ∧ object.size ≤ 16777216 ∧ whole = (sha256, object.size) ∧
        ∃ before, log = before ++ [⟨.join [whole.1], some whole⟩] := by
  rw [laidCertificate]
  refine leads_bind ((archive_does online serves name proper fun bytes fine =>
    (((FvapiProof.Bundle.Claims.takes hash).1 bytes.size sha256 bytes).mp fine).digest).leads clean
      asked) fun log got more clean came => ?_
  split
  · exact leads_pure clean fun _ bad => by cases bad
  · rename_i bytes
    obtain ⟨fine, came⟩ := came bytes rfl
    have counts := ((FvapiProof.Bundle.Claims.takes hash).1 bytes.size sha256 bytes).mp fine
    have came : Came log sha256 bytes := came.imp id fun ⟨⟨set, answers⟩, kept⟩ =>
      ⟨⟨service, Set.mono set more.subset, answers⟩, kept⟩
    refine leads_put (fun one inside => ?_) clean fun sum clean => ?_
    · cases List.mem_singleton.mp inside
      exact name
    · split
      · rename_i same
        refine leads_pure clean fun whole is => ?_
        cases is
        exact ⟨bytes, counts.digest, Came.mono came (List.subset_append_left _ _), counts.some_,
          counts.bound, rfl, log, by rw [same]⟩
      · exact leads_pure clean fun _ bad => by cases bad

theorem verdict_word {text : String} {verdict : FvapiKit.Verdict}
    (same : Fvapi.Check.verdict? text = some verdict) : text = word verdict := by
  have there := List.find?_some same
  rw [← of_decide_eq_true there]
  cases verdict <;> rfl

theorem word_some (verdict : FvapiKit.Verdict) : word verdict ≠ "" := by
  cases verdict <;> decide

/-- Where the archive behind an answer lies, if it was taken. -/
def Placed (hash : Bytes → String) (log : Log) (answer : Value) (path : Option String) : Prop :=
  ∀ one, path = some one → ∃ archive bundle, Brought hash log archive bundle ∧
    FvapiSpec.Bundle.Refers hash archive bundle answer ∧ Lies log (hash archive) one

theorem Placed.mono {first second : Log} {answer : Value} {path : Option String}
    (placed : Placed hash first answer path) (inside : first ⊆ second) :
    Placed hash second answer path := fun one is =>
  let ⟨archive, bundle, brought, refers, lies⟩ := placed one is
  ⟨archive, bundle, Brought.mono brought inside, refers, Lies.mono lies inside⟩

theorem rechecking_leads {one : Checking} {answer : Value} {verdict : FvapiKit.Verdict}
    {sha256 release : String} {axioms : List String} {question : Question}
    (clean : Clean hash args service now) (put : question.Put args now said)
    (known : Known hash service now (said.lookup "--profile") settings variables)
    (started : ⟨.start settings.cache, .ok ()⟩ ∈ now) (spec : one.spec = question.spec)
    (installed : Installed now release) (permits : Permitted said axioms)
    (answered : Answered now (Request.check question) 200 (.json answer))
    (about : answer.get? "input_sha256" = some (.str (hash question.input)))
    (verdict_ : textAt answer "verdict" = word verdict) (named : certificate answer = some sha256) :
    Leads hash args service now
      (rechecking hash settings release axioms one question.input answer verdict sha256)
      fun log out => Placed hash log answer out.1 ∧ (out.2.judged.causes = [] →
        ∃ case : Certified, case.Stands hash args log said answer out.2.judged.kernels ∧
          case.Report hash log answer out.1 out.2) := by
  have online : Online args := ⟨_, _, _, put.line, no_export put.line (by decide)⟩
  have nowhere : ∀ log, Placed hash log answer none := fun _ _ bad => by cases bad
  obtain ⟨other, set, answers⟩ := answered
  have sha := (certificate_name rfl answers named).1
  obtain ⟨coverage, covers⟩ := check_coverage rfl answers
  have coverage_ : textAt answer "coverage" = coverage := by rw [textAt, covers]; rfl
  rw [rechecking]
  dsimp only
  refine leads_bind (offered_leads clean ⟨_, known.there⟩ online known.serves (.check put)
    ⟨other, set, answers⟩) fun log out more clean holds => ?_
  replace known := known.mono more.subset
  replace started := more.subset started
  replace installed := Installed.mono installed more.subset
  replace put := Put.mono put more.subset
  replace set := Set.mono set more.subset
  replace answers := Answers.mono answers more.subset
  split
  · exact leads_pure clean ⟨nowhere _, fun bad => by cases bad⟩
  · rename_i bundle archive_
    obtain ⟨archive, digest, brought, agrees⟩ := holds bundle archive_ rfl
    subst digest
    obtain ⟨id, revision, refers⟩ :=
      (FvapiProof.Bundle.Claims.agrees hash archive bundle answer).1.mp agrees
    have placed : Placed hash log answer (some (objectPath settings.cache (hash archive))) :=
      fun one is => by
        cases is
        exact ⟨archive, bundle, brought, refers, path_lies started brought.named⟩
    split
    · exact leads_pure clean ⟨placed, fun bad => by cases bad⟩
    · rename_i checker_ each found
      obtain ⟨checks, among, shares⟩ := checkerOf_says found
      have member : each ∈ bundle.manifest.exports := by
        obtain ⟨place, short, is⟩ := List.getElem_of_mem among
        obtain ⟨proof, -, exported⟩ := shares place (by rw [List.getElem?_eq_getElem short, is])
        exact List.mem_of_getElem? exported
      have names := piece_names brought.whole.manifest member
      refine leads_bind ((gathered_does online known.serves names fun piece inside =>
        .piece brought.whole brought.text
          (.inl ⟨answer, ⟨_, .check put, other, set, answers⟩, refers⟩) member
          inside).leads clean ⟨_, known.there⟩) fun log failed more clean _ => ?_
      replace known := known.mono more.subset
      replace started := more.subset started
      replace installed := Installed.mono installed more.subset
      replace put := Put.mono put more.subset
      replace set := Set.mono set more.subset
      replace answers := Answers.mono answers more.subset
      replace placed := placed.mono more.subset
      replace brought := Brought.mono brought more.subset
      split
      · exact leads_pure clean ⟨placed, fun bad => by cases bad⟩
      · refine leads_put names clean fun sum clean => ?_
        have more : log ⊆ log ++ [⟨.source each.pieces, sum⟩] := List.subset_append_left _ _
        replace known := known.mono more
        replace started := more started
        replace installed := Installed.mono installed more
        replace put := Put.mono put more
        replace set := Set.mono set more
        replace answers := Answers.mono answers more
        replace placed := placed.mono more
        replace brought := Brought.mono brought more
        split
        · rename_i same
          have source : ⟨.source each.pieces, some (each.sha256, each.bytes)⟩ ∈
              log ++ [⟨.source each.pieces, sum⟩] := by rw [same]; exact last_mem
          refine leads_bind (laidCertificate_leads clean ⟨_, known.there⟩ online known.serves sha
            (.archive sha (.inr ⟨answer, ⟨_, .check put, other, set, answers⟩, .inr named⟩)))
              fun log got more clean laid_ => ?_
          replace known := known.mono more.subset
          replace started := more.subset started
          replace set := Set.mono set more.subset
          replace answers := Answers.mono answers more.subset
          replace installed := Installed.mono installed more.subset
          replace put := Put.mono put more.subset
          replace placed := placed.mono more.subset
          replace brought := Brought.mono brought more.subset
          replace source := more.subset source
          split
          · exact leads_pure clean ⟨placed, fun bad => by cases bad⟩
          · rename_i whole
            obtain ⟨object, digest, had, least, most, own, before, steps⟩ := laid_ _ rfl
            have chosen := known.profile.chosen known.there
            refine leads_put ⟨installed, _, said, _, put.line, chosen⟩ clean fun ready clean => ?_
            generalize asks : ({
              checker := checker_
              input := question.input
              verdict
              output := (answer.get? "output").getD .null
              permitted := axioms
              targets := settings.profile.comparatorTargets } : Answering) = wanted at *
            have more : log ⊆ log ++ [⟨.answering wanted settings.profile release, ready⟩] :=
              List.subset_append_left _ _
            refine leads_bind (judging_leads
              (stated := (⟨.answering wanted settings.profile release, ·⟩)) clean put.line
              (by rw [steps, List.append_assoc]; rfl) (Installed.mono installed more)
              (Chosen.mono chosen more) known.runs permits rfl rfl rfl)
                fun last judged more' clean stands => leads_pure clean
                  ⟨placed.mono fun _ h => more'.subset (more h), fun none_ => ?_⟩
            obtain ⟨trial, name_, permitted_, profile_, release_, whole_, stands, report, modules,
              said_, statement, borrowed⟩ := stands none_
            obtain ⟨_, _, _, _, made, _, sums, order, checks', time⟩ := trial
            dsimp only at name_ permitted_ profile_ release_ whole_
            subst name_ permitted_ profile_ release_ whole_ asks
            have inside : log ⊆ last := fun _ h => more'.subset (more h)
            refine ⟨{
              question
              archive
              bundle
              checker := checker_
              each
              verdict
              trial := ⟨_, _, _, _, made, _, sums, order, checks', time⟩ }, {
                question := Put.mono put inside
                answered := ⟨⟨other, Set.mono set inside, Answers.mono answers inside⟩, about⟩
                brought := ⟨Brought.mono brought inside, refers, id, revision⟩
                checker := ⟨coverage, covers, by rw [checks, spec, coverage_]⟩
                each := by rw [← spec]; exact ⟨among, shares⟩
                source := inside source
                verdict := text_says verdict_ (word_some _)
                certificate := ⟨object, by rw [named, digest],
                  digest.symm ▸ Came.mono had inside, least, most, digest.symm ▸ own⟩
                name := rfl
                trial := stands }, {
                path := ⟨_, rfl, path_lies (inside started) brought.named⟩
                trial := report
                checker := rfl
                input := rfl
                verdict := ?_
                output := by
                  dsimp only
                  rw [print_canonical]
                said := said_ }⟩
            cases verdict <;> rfl
        · exact leads_pure clean ⟨placed, fun bad => by cases bad⟩

/-! ## The whole command -/

/-- What he brings for a re-check, by the log. -/
def Ready (log : Log) (axioms : Option (List String)) (own : Option (String × List String)) :
    Prop := own.map Prod.snd = axioms ∧
  ∀ release axioms, own = some (release, axioms) → Installed log release

theorem Ready.mono {first second : Log} {axioms : Option (List String)}
    {own : Option (String × List String)} (ready : Ready first axioms own)
    (inside : first ⊆ second) : Ready second axioms own :=
  ⟨ready.1, fun _ _ same => Installed.mono (ready.2 _ _ same) inside⟩

theorem ownSide_leads {option : Option String} (clean : Clean hash args service now)
    (known : Known hash service now option settings variables) (axioms : Option (List String)) :
    Leads hash args service now (ownSide settings axioms) fun log own => Ready log axioms own := by
  cases axioms with
  | none => exact leads_pure clean ⟨rfl, fun _ _ bad => by cases bad⟩
  | some axioms =>
    refine leads_bind (installed_leads clean known) fun log release _ clean installed =>
      leads_pure clean ⟨rfl, fun _ _ same => ?_⟩
    cases same
    exact installed

/-- An answer that lacks something is told with just that. -/
theorem uncertified_good {one : Checking} {question : Question} {answer : Value} {cause : String}
    {causes : List String} {log : Log} (put : question.Put args log said)
    (answered : Answered log (Request.check question) 200 (.json answer))
    (about : answer.get? "entry" = some (.str question.id) ∧
      answer.get? "revision" = some (.int question.revision))
    (verified : one.axioms.isSome = (said.lookup "--verify").isSome)
    (lack : lacks hash question.input answer = some cause)
    (same : causes = if cause = "input_mismatch" ∨ (said.lookup "--verify").isSome ∨
      (said.lookup "--require-certificate").isSome then [cause] else []) :
    Good hash args log (.checked (uncertified hash one question.input answer cause causes)) := by
  have causes_ : ∀ recheck, (uncertified hash one question.input answer cause causes).recheck =
      some recheck → recheck.judged.causes = [cause] := fun recheck there => by
    rw [uncertified] at there
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp there
    rfl
  refine ⟨⟨said, question, put, answered, about.1, about.2, ?_, ?_,
    fun recheck there other is => ?_,
    fun _ bad => by cases bad⟩, fun _ bad => (by cases bad), fun told recheck is there none_ => ?_⟩
  · rw [against]
    simp only [uncertified, lack]
    exact same
  · rw [uncertified, Option.isSome_map]
    exact verified
  · rw [uncertified] at is
    cases lack.symm.trans is
    exact causes_ recheck there
  · cases is
    rw [causes_ recheck there] at none_
    cases none_

theorem certificateOf_same (answer : Value) : certificateOf answer = certificate answer := rfl

theorem check_leads {one : Checking} (clean : Clean hash args service now)
    (line : Line args "check" said [one.id, one.file])
    (known : Known hash service now (said.lookup "--profile") settings variables)
    (started : ⟨.start settings.cache, .ok ()⟩ ∈ now) (spec : said.lookup "--spec" = some one.spec)
    (revision : said.lookup "--revision" = some (toString one.revision))
    (id : FvapiSpec.Wire.ScalarDenotes .ident (.str one.id))
    (spec_ : FvapiSpec.Wire.ScalarDenotes .ident (.str one.spec))
    (verified : one.axioms.isSome = (said.lookup "--verify").isSome)
    (permits : ∀ axioms, one.axioms = some axioms → Permitted said axioms)
    (certified : one.certified = true ↔ (said.lookup "--verify").isSome = true ∨
      (said.lookup "--require-certificate").isSome = true) :
    Leads hash args service now (check hash settings one) (Good hash args) := by
  have online : Online args := ⟨_, _, _, line, no_export line (by decide)⟩
  rw [check]
  refine leads_bind ((needs_does settings).leads clean ⟨_, known.there⟩)
    fun log own_ more clean is => ?_
  replace known := known.mono more.subset
  replace started := more.subset started
  obtain ⟨rfl, set⟩ := known.serves _ is
  refine leads_bind (ownSide_leads clean known one.axioms) fun log own more clean owns => ?_
  replace known := known.mono more.subset
  replace started := more.subset started
  replace set := Set.mono set more.subset
  refine leads_bind (inputOf_leads clean line) fun log input more clean had => ?_
  replace known := known.mono more.subset
  replace started := more.subset started
  replace set := Set.mono set more.subset
  replace owns := owns.mono more.subset
  have put : (⟨one.id, one.file, one.spec, one.revision, input⟩ : Question).Put args log said :=
    ⟨line, spec, revision, ⟨id, spec_⟩, had⟩
  have same : one.request input =
      Request.check ⟨one.id, one.file, one.spec, one.revision, input⟩ := by
    simp [Checking.request, Request.check, String.append_assoc]
    rfl
  rw [same]
  refine leads_bind ((ask_does online set (.asked (.check put))).leads clean ⟨_, known.there⟩)
    fun log heard more clean comes => ?_
  replace known := known.mono more.subset
  replace started := more.subset started
  replace set := Set.mono set more.subset
  replace put := Put.mono put more.subset
  replace owns := owns.mono more.subset
  dsimp only
  split
  · rename_i answer
    have answered : Answered log
        (Request.check ⟨one.id, one.file, one.spec, one.revision, input⟩) 200 (.json answer) :=
      ⟨_, set, comes 200 _ rfl⟩
    split
    · rename_i about
      split
      · rename_i verdict verdict_
        split
        · rename_i other
          exact leads_pure clean (uncertified_good (question := ⟨_, _, _, _, input⟩) put answered
            about verified (ite_eq_left other) (by simp))
        · rename_i right
          rw [certificateOf_same]
          split
          · rename_i none_
            refine leads_pure clean (uncertified_good (question := ⟨_, _, _, _, input⟩) put answered
              about verified ((ite_eq_right right).trans (ite_eq_left none_)) ?_)
            by_cases want : one.certified = true
            · rw [ite_eq_left want, ite_eq_left (.inr (certified.mp want))]
            · rw [ite_eq_right want, ite_eq_right fun other =>
                other.elim (by decide) fun other => want (certified.mpr other)]
          · rename_i sha256 named
            have there : ¬ certificate answer = none := by rw [named]; exact fun bad => by cases bad
            have full : lacks hash input answer = none :=
              (ite_eq_right right).trans (ite_eq_right there)
            split
            · have none_ : one.axioms = none := owns.1.symm
              refine leads_pure clean ⟨⟨said, _, put, answered, about.1, about.2, ?_, ?_,
                fun _ bad => (by cases bad), fun _ bad => by cases bad⟩,
                  fun _ bad => (by cases bad), fun _ _ is bad => ?_⟩
              · rw [against]
                simp only [full]
                rfl
              · rw [← verified, none_]
                rfl
              · cases is
                cases bad
            · rename_i release axioms
              have some_ : one.axioms = some axioms := owns.1.symm
              refine leads_bind (rechecking_leads clean put known started rfl (owns.2 _ _ rfl)
                (permits _ some_) answered (Classical.not_not.mp right) (verdict_word verdict_)
                named) fun last out more clean came => ?_
              obtain ⟨path, recheck⟩ := out
              refine leads_pure clean ⟨⟨said, _, Put.mono put more.subset,
                Answered.mono answered more.subset, about.1, about.2, ?_, ?_, fun _ _ _ bad => ?_,
                  came.1⟩, fun _ bad => (by cases bad), fun _ _ is there' none_ => ?_⟩
              · rw [against]
                simp only [full]
                rfl
              · rw [← verified, some_]
                rfl
              · cases full.symm.trans bad
              · cases is
                cases there'
                exact ⟨said, came.2 none_⟩
      · exact leads_stop clean trivial
    · exact leads_stop clean trivial
  · exact leads_stop clean (told_plain _ _)

end FvapiProof.Client
