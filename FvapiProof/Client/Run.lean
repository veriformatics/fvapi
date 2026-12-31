import FvapiProof.Client.Checked

/-! The commands, from the command line on (contract U9 D1, E). -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes Bundle)
open Fvapi.Json (Value)
open Fvapi.Client FvapiSpec.Client

variable {hash : Bytes → String} {args : List String} {now : Log} {settings : Settings}
  {said : Options} {variables : Variables} {option : Option String} {service : Service}

/-! ## A lookup -/

theorem lookup_leads {keys : List (String × String)} {challenge : Option Challenge}
    (clean : Clean hash args service now) (line : Line args "lookup" said [])
    (known : Known hash service now (said.lookup "--profile") settings variables)
    (started : ⟨.start settings.cache, .ok ()⟩ ∈ now) (asked : Asked said challenge)
    (alone : challenge.isSome → said.lookup "--digest" = none)
    (some_ : challenge = none → keys ≠ [])
    (named : keys = [("--spec", "spec_id"), ("--sha256", "artifact_sha256"),
      ("--digest", "statement_digest")].filterMap fun (option, key) =>
        (said.lookup option).map fun text => (key, text)) :
    Leads hash args service now (lookup hash settings keys challenge) (Good hash args) := by
  have none_ := no_export line (by decide)
  have online : Online args := ⟨_, _, _, line, none_⟩
  rw [lookup]
  refine leads_bind ((needs_does settings).leads clean ⟨_, known.there⟩)
    fun log own_ more clean is => ?_
  replace known := known.mono more.subset
  replace started := more.subset started
  obtain ⟨rfl, set⟩ := known.serves _ is
  refine leads_bind (statingAny_leads clean line known asked) fun log own more clean brings => ?_
  replace known := known.mono more.subset
  replace started := more.subset started
  replace set := Set.mono set more.subset
  obtain ⟨keyed, full⟩ := keys_known asked alone some_ named brings
  dsimp only
  generalize keys ++ (own.map fun one => ("statement_digest", one.stated.digest)).toList = keys
    at keyed full ⊢
  have same : ({
      route := .lookup
      path := "/v1/lookup"
      body := some (Fvapi.Json.print (Command.keyValue keys)) } : Request) =
      Request.lookup keys := by rw [print_canonical]; rfl
  rw [same]
  refine leads_bind ((ask_does online set (.asked (.lookup line keyed full))).leads clean
    ⟨_, known.there⟩)
    fun log heard more clean comes => ?_
  replace known := known.mono more.subset
  replace started := more.subset started
  replace set := Set.mono set more.subset
  replace keyed := Keys.mono keyed more.subset
  replace brings := brings.mono more.subset
  split
  · rename_i hit
    have answers := comes 200 _ rfl
    refine leads_bind (offered_leads clean ⟨_, known.there⟩ online known.serves
      (.lookup line keyed full) ⟨_, set, answers⟩) fun log out more clean holds_ => ?_
    split
    · exact leads_pure clean (mismatched_good _)
    · rename_i bundle sha256
      obtain ⟨archive, digest, brought, agrees⟩ := holds_ bundle sha256 rfl
      subst digest
      obtain ⟨hit_, has⟩ := Bool.and_eq_true_iff.mp agrees
      obtain ⟨id, revision, refers⟩ :=
        (FvapiProof.Bundle.Claims.agrees hash archive bundle hit).1.mp hit_
      have found : Found hash log said hit bundle.manifest.entry
          (objectPath settings.cache (hash archive)) archive bundle := {
        answered := ⟨keys, Keys.mono keyed more.subset,
          ⟨_, Set.mono set more.subset, Answers.mono answers more.subset⟩, holds_has has⟩
        brought
        id
        revision
        refers
        entry := rfl
        path := path_lies (more.subset started) brought.named }
      replace known := known.mono more.subset
      replace brings := brings.mono more.subset
      split
      · refine leads_pure clean ⟨⟨said, archive, bundle, line, found, ?_⟩,
          fun _ bad => (by cases bad), fun _ _ bad => by cases bad⟩
        rw [show said.lookup "--challenge" = none from brings]
        rfl
      · rename_i own
        have owns : Owns log said own := brings
        have judges_ := verifying_leads clean line known owns brought.whole brought.text (.inl
          ⟨hit, ⟨_, .lookup line (Keys.mono keyed more.subset) full, _, Set.mono set more.subset,
            Answers.mono answers more.subset⟩, refers⟩)
        rw [none_] at judges_
        refine leads_bind judges_ fun last judged more clean pass => leads_pure clean
          ⟨⟨said, archive, bundle, line, Found.mono found more.subset, ?_⟩,
            fun other is causes => ?_, fun _ _ bad => by cases bad⟩
        · rw [owns.file]
          rfl
        · cases is
          obtain ⟨case, rfl, rfl, stands, report⟩ := pass causes
          exact ⟨said, case, ⟨line, Found.mono found more.subset⟩, stands, report⟩
  · rename_i miss
    have answers := comes 404 _ rfl
    split
    · rename_i misses
      obtain ⟨detail, words⟩ := miss_detail rfl answers
      exact leads_pure clean ⟨⟨said, line, _, keys, miss, detail, set, keyed, answers,
        text_says misses (by decide), words, scrubbed_says words⟩,
          fun _ bad => (by cases bad), fun _ _ bad => by cases bad⟩
    · exact leads_stop clean (told_plain _ _)
  · exact leads_stop clean (told_plain _ _)

/-! ## A fetch -/

theorem shown_leads {id : String} {revision : Option Nat} (clean : Clean hash args service now)
    (line : Line args "fetch" said [id]) (known : Known hash service now option settings variables)
    (other : ¬ Sha256 id) (ident : FvapiSpec.Wire.ScalarDenotes .ident (.str id))
    (number : said.lookup "--revision" = revision.map toString) :
    Leads hash args service now (shown settings id revision) fun log answer =>
      Shown log said id answer := by
  have online : Online args := ⟨_, _, _, line, no_export line (by decide)⟩
  rw [shown]
  refine leads_bind ((needs_does settings).leads clean ⟨_, known.there⟩)
    fun log own_ more clean is => ?_
  replace known := known.mono more.subset
  obtain ⟨rfl, set⟩ := known.serves _ is
  dsimp only
  have same : ({
      route := .entry
      path := "/v1/entries/" ++ id ++ revision.elim "" fun n => s!"?revision={n}" } : Request) =
      Request.entry id (said.lookup "--revision") := by
    rw [Request.entry, number]
    cases revision with
    | none => rfl
    | some n =>
      simp
      rfl
  rw [same]
  refine leads_bind ((ask_does online set (.asked (.entry line other ident fun text there =>
    ?_))).leads clean ⟨_, known.there⟩) fun log heard more clean comes => ?_
  · rw [number] at there
    obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.mp there
    exact ⟨n, rfl⟩
  · split
    · rename_i answer
      split
      · rename_i fine
        refine leads_pure clean ⟨⟨_, Set.mono set more.subset, comes 200 _ rfl⟩, fine.1,
          fun text there => ?_⟩
        rw [number] at there
        obtain ⟨n, some_, rfl⟩ := Option.map_eq_some_iff.mp there
        have fine := fine.2
        rw [some_] at fine
        exact ⟨n, rfl, of_decide_eq_true fine⟩
      · exact leads_stop clean trivial
    · exact leads_stop clean (told_plain _ _)

/-- The archive is what he asked for. -/
def Belongs (hash : Bytes → String) (log : Log) (said : Options) (what : String) (archive : Bytes)
    (bundle : Bundle) : Prop :=
  Sha256 what ∧ hash archive = what ∧ said.lookup "--revision" = none ∨
    ¬ Sha256 what ∧ ∃ answer, Shown log said what answer ∧
      (∀ name ∈ FvapiSpec.Bundle.own, answer.get? name = bundle.manifest.entry.get? name) ∧
      FvapiSpec.Bundle.Refers hash archive bundle answer

theorem named_leads {what : String} {revision : Option Nat} (clean : Clean hash args service now)
    (line : Line args "fetch" said [what])
    (known : Known hash service now option settings variables)
    (number : said.lookup "--revision" = revision.map toString)
    (kind : Fvapi.Wire.HasShape (.scalar .sha256) (.str what) ∧ revision = none ∨
      ¬ Fvapi.Wire.HasShape (.scalar .sha256) (.str what) ∧
        Fvapi.Wire.HasShape (.scalar .ident) (.str what)) :
    Leads hash args service now (Fvapi.Client.named hash settings what revision) fun log out =>
      ∀ bundle name, out = .ok (bundle, name) → ∃ archive, hash archive = name ∧
        Brought hash log archive bundle ∧ Belongs hash log said what archive bundle := by
  have online : Online args := ⟨_, _, _, line, no_export line (by decide)⟩
  rw [Fvapi.Client.named]
  rcases kind with ⟨sha, none_⟩ | ⟨other, ident⟩
  · simp only [sha, decide_true, ↓reduceIte]
    refine (brought_leads clean ⟨_, known.there⟩ online known.serves sha
      (.archive sha (.inl ⟨said, line⟩)) fun bytes fine =>
        (((FvapiProof.Bundle.Claims.takes hash).1 _ what bytes).mp fine).digest).mono
          fun log out _ holds_ bundle name same => ?_
    obtain ⟨rfl, archive, digest, brought, -⟩ := holds_ bundle name same
    exact ⟨archive, digest, brought, .inl ⟨sha, digest, by rw [number, none_]; rfl⟩⟩
  · simp only [other, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine leads_bind (shown_leads clean line known other ident number)
      fun log answer more clean shown_ => ?_
    replace known := known.mono more.subset
    refine (offered_leads clean ⟨_, known.there⟩ online known.serves
      (.entry line other ident fun text there => by
        rw [number] at there
        obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.mp there
        exact ⟨n, rfl⟩) shown_.1).mono
      fun log out more holds_ bundle name same => ?_
    obtain ⟨archive, digest, brought, agrees⟩ := holds_ bundle name same
    obtain ⟨own, refers⟩ := (FvapiProof.Bundle.Claims.agrees hash archive bundle answer).2.mp agrees
    exact ⟨archive, digest, brought, .inr
      ⟨other, answer, Shown.mono shown_ more.subset, own, refers⟩⟩

theorem content_same (bundle : Bundle) : content bundle = FvapiSpec.Bundle.content bundle := by
  rw [content, show Fvapi.Bundle.Manifest.print bundle.manifest =
    ⟨(FvapiSpec.Bundle.print bundle.manifest).toArray⟩ from print_canonical _]
  rfl

theorem written_same {bundle : Bundle} {archive : Bytes}
    (text : archive.data.toList = FvapiSpec.Bundle.archive (FvapiSpec.Bundle.content bundle)) :
    Fvapi.Bundle.write bundle = archive := by
  refine FvapiProof.Bundle.oct_inj ?_
  change FvapiProof.Bundle.oct (Fvapi.Bundle.Archive.write (content bundle)) = _
  rw [FvapiProof.Bundle.write_words, content_same]
  exact text.symm

theorem told_refers (bundle : Bundle) (archive : Bytes) :
    FvapiSpec.Bundle.Refers hash archive bundle
      (.obj [("bundle", bundleValue bundle (hash archive) archive.size)]) := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [bundleValue, FvapiProof.Bundle.get_object]
    rfl
  · rw [bundleValue, FvapiProof.Bundle.get_object]
    rfl
  · rw [bundleValue, FvapiProof.Bundle.get_object, FvapiProof.Bundle.unpacked_same]
    rfl

theorem fetch_leads {what folder : String} {revision : Option Nat}
    (clean : Clean hash args service now)
    (line : Line args "fetch" said [what])
    (known : Known hash service now option settings variables)
    (started : ⟨.start settings.cache, .ok ()⟩ ∈ now) (there : said.lookup "-o" = some folder)
    (number : said.lookup "--revision" = revision.map toString)
    (kind : Fvapi.Wire.HasShape (.scalar .sha256) (.str what) ∧ revision = none ∨
      ¬ Fvapi.Wire.HasShape (.scalar .sha256) (.str what) ∧
        Fvapi.Wire.HasShape (.scalar .ident) (.str what)) :
    Leads hash args service now (fetch hash settings what revision folder) (Good hash args) := by
  rw [fetch]
  refine leads_put (.inl ⟨"fetch", said, [what], line, .inr there⟩) clean fun answer clean => ?_
  have first : now ⊆ now ++ [⟨.text folder, answer⟩] := List.subset_append_left _ _
  replace known := known.mono first
  replace started := first started
  split
  · have new : ⟨.text folder, .missing⟩ ∈ now ++ [⟨.text folder, .missing⟩] := last_mem
    refine leads_bind (named_leads clean line known number kind) fun log out more clean holds_ => ?_
    split
    · exact leads_pure clean (mismatched_good _)
    · rename_i bundle sha256
      obtain ⟨archive, digest, brought, belongs⟩ := holds_ bundle sha256 rfl
      subst digest
      rw [content_same, written_same brought.text]
      refine leads_put ⟨⟨said, what, line, there⟩, brought.whole.proper, more.subset new⟩ clean
        fun answer clean => ?_
      have inside : log ⊆ log ++ [⟨.unpack (FvapiSpec.Bundle.content bundle) folder, answer⟩] :=
        List.subset_append_left _ _
      cases answer with
      | error why => exact leads_stop clean trivial
      | ok done =>
        exact leads_pure clean ⟨⟨said, what, archive, bundle, line, {
          asked := belongs.imp id fun ⟨other, answer, shown_, rest⟩ =>
            ⟨other, answer, Shown.mono shown_ inside, rest⟩
          brought := Brought.mono brought inside
          named := there
          new := inside (more.subset new)
          unpacked := last_mem }, rfl, path_lies (inside (more.subset started)) brought.named,
            told_refers bundle archive⟩, fun _ bad => (by cases bad), fun _ _ bad => by cases bad⟩
  · exact leads_stop clean trivial

/-! ## A folder of his -/

theorem packed_leads {folder : String} (clean : Clean hash args service now)
    (line : Line args "verify" said [folder]) :
    Leads hash args service now (packed hash folder) fun log out =>
      ∀ bundle name, out = .ok (bundle, name) → ∃ archive, hash archive = name ∧
        Folded args log said archive ∧ FvapiSpec.Bundle.Whole hash bundle ∧
        archive.data.toList = FvapiSpec.Bundle.archive (FvapiSpec.Bundle.content bundle) := by
  rw [packed]
  refine leads_put ⟨said, line⟩ clean fun answer clean => ?_
  split
  · exact leads_stop clean trivial
  · exact leads_stop clean trivial
  · rename_i bytes
    have given : ⟨.manifest folder, .bytes bytes⟩ ∈ now ++ [⟨.manifest folder, .bytes bytes⟩] :=
      last_mem
    split
    · rename_i manifest read_
      split
      · rename_i fine
        obtain ⟨shaped, same⟩ := (FvapiProof.Bundle.Claims.manifests bytes manifest).mp read_
        refine leads_put ⟨⟨said, line⟩, bytes, manifest, given, shaped, same, rfl,
          (FvapiProof.Bundle.ruled_iff _).mp fine⟩ clean fun answer clean => ?_
        split
        · exact leads_pure clean fun _ _ bad => by cases bad
        · rename_i files
          dsimp only
          split
          · exact leads_pure clean fun _ _ bad => by cases bad
          · rename_i bundle whole
            refine leads_pure clean fun other name same => ?_
            cases same
            obtain ⟨whole, text⟩ := (FvapiProof.Bundle.Claims.bundles hash _ bundle).mp whole
            exact ⟨_, rfl, ⟨folder, bytes, manifest.files, files, line,
              List.mem_append_left _ given, last_mem, FvapiProof.Bundle.write_words _⟩, whole,
                text⟩
      · exact leads_pure clean fun _ _ bad => by cases bad
    · split
      · dsimp only
        split
        · exact leads_stop clean trivial
        · exact leads_pure clean fun _ _ bad => by cases bad
      · exact leads_pure clean fun _ _ bad => by cases bad

theorem verify_leads {folder : String} {challenge : Challenge} (clean : Clean hash args service now)
    (line : Line args "verify" said [folder])
    (known : Known hash service now (said.lookup "--profile") settings variables)
    (asked : Asked said (some challenge)) :
    Leads hash args service now (verify hash settings folder challenge (said.lookup "--export"))
      (Good hash args) := by
  rw [verify]
  refine leads_bind (packed_leads clean line) fun log out more clean holds_ => ?_
  replace known := known.mono more.subset
  split
  · exact leads_pure clean (mismatched_good _)
  · rename_i bundle sha256
    obtain ⟨archive, digest, folded, whole, text⟩ := holds_ bundle sha256 rfl
    subst digest
    refine leads_bind (stating_leads clean line known asked) fun log own more clean owns => ?_
    replace known := known.mono more.subset
    replace folded := Folded.mono folded more.subset
    refine leads_bind (verifying_leads clean line known owns whole text (.inr ⟨said, folded⟩))
      fun last judged more clean pass => leads_pure clean ⟨trivial, fun other is causes => ?_,
        fun _ _ bad => by cases bad⟩
    cases is
    obtain ⟨case, rfl, rfl, stands, report⟩ := pass causes
    exact ⟨said, case, Folded.mono folded more.subset, stands, report⟩

/-! ## One run -/

/-- The service of a run that has none. -/
def nobody : Service := ⟨⟨"", false⟩, "", none⟩

/-- How a whole run ends: one service, every question by right, + what it tells. -/
def Finished (hash : Bytes → String) (args : List String) (log : Log) :
    Except Told Told → Prop
  | .ok told => (∃ service, Clean hash args service log) ∧ Good hash args log told
  | .error told => (∃ service, Clean hash args service log) ∧ Plain told

theorem Leads.finished {flow : Flow Told}
    (leads : Leads hash args service now flow (Good hash args)) :
    After flow now (Finished hash args) :=
  after_mono leads fun log result ⟨_, clean, holds⟩ => by
    cases result <;> exact ⟨⟨service, clean⟩, holds⟩

theorem program_leads : After (program hash args) [] (Finished hash args) := by
  rw [program]
  split
  · exact Leads.finished (service := nobody) (leads_stop .nil trivial)
  · rename_i command profile read_
    have means := read_means read_
    have named : ∀ path, profile = some path → ∀ log, Looks args log path := by
      intro path same log
      cases command with
      | lookup keys challenge =>
        obtain ⟨said, line, profile_, -⟩ := means
        exact .inl ⟨_, said, _, line, .inl (profile_ ▸ same)⟩
      | fetch what revision folder =>
        obtain ⟨said, line, none_, -⟩ := means
        rw [none_] at same
        cases same
      | verify folder challenge whole =>
        obtain ⟨said, line, profile_, -⟩ := means
        exact .inl ⟨_, said, _, line, .inl (profile_ ▸ same)⟩
      | check one =>
        obtain ⟨said, line, profile_, -⟩ := means
        exact .inl ⟨_, said, _, line, .inl (profile_ ▸ same)⟩
    have first := fun service : Service =>
      read_leads (hash := hash) (service := service) profile named .nil fun _ bad => by cases bad
    refine after_bind.mpr fun log result run => ?_
    cases result with
    | error told =>
      obtain ⟨-, clean, plain⟩ := first nobody log _ run
      exact ⟨⟨nobody, clean⟩, plain⟩
    | ok settings =>
    obtain ⟨service, own⟩ : ∃ service, ∀ own, settings.service = .ok own → own = service := by
      cases settings.service with
      | error => exact ⟨nobody, fun _ bad => by cases bad⟩
      | ok service => exact ⟨service, fun _ same => by cases same; rfl⟩
    obtain ⟨-, clean, known⟩ := first service log _ run
    obtain ⟨variables, known⟩ := known own
    refine Leads.finished (service := service) ?_
    refine leads_put ⟨variables, known.there, known.cache⟩ clean fun answer clean => ?_
    replace known := known.mono (List.subset_append_left _ [⟨.start settings.cache, answer⟩])
    split
    · exact leads_stop clean trivial
    · have started : ⟨.start settings.cache, .ok ()⟩ ∈ log ++ [⟨.start settings.cache, .ok ()⟩] :=
        last_mem
      cases command with
      | lookup keys challenge =>
        obtain ⟨said, line, rfl, asked, alone, some_, named⟩ := means
        exact lookup_leads clean line known started asked alone some_ named
      | fetch what revision folder =>
        obtain ⟨said, line, -, there, number, kind⟩ := means
        exact fetch_leads clean line known started there number kind
      | verify folder challenge whole =>
        obtain ⟨said, line, rfl, asked, rfl⟩ := means
        exact verify_leads clean line known asked
      | check one =>
        obtain ⟨said, line, rfl, spec, revision, id, spec_, verified, permits, certified⟩ := means
        exact check_leads clean line known started spec revision id spec_ verified permits certified

end FvapiProof.Client
