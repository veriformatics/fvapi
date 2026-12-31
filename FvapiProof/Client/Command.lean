import FvapiProof.Client.Asking

/-! What the words behind a command say (contract U9 D, E). -/
namespace FvapiProof.Client

open Fvapi.Client FvapiSpec.Client

/-! ## Options -/

theorem split_words {known alone : List String} : ∀ (words : List String)
    {said : List (String × String)} {others : List String},
    Command.split known alone words = .ok (said, others) → Words known alone words said others
  | [], _, _, same => by
    cases same
    exact .nothing
  | [item], _, _, same => by
    rw [Command.split] at same
    split at same
    · rename_i stands
      cases same
      exact .flag (List.contains_iff_mem.mp stands) rfl .nothing
    · rename_i apart
      split at same
      · cases same
      · rename_i no
        split at same
        · cases same
        · rename_i plain
          cases same
          exact .other (fun inside => no (List.contains_iff_mem.mpr inside))
            (fun inside => apart (List.contains_iff_mem.mpr inside)) (by simpa using plain) .nothing
  | item :: value :: later, said, others, same => by
    rw [Command.split] at same
    split at same
    · rename_i stands
      simp only [bind, Except.bind] at same
      split at same
      · cases same
      · rename_i pair there
        split at same
        · cases same
        · rename_i once
          cases same
          exact .flag (List.contains_iff_mem.mp stands) (Option.not_isSome_iff_eq_none.mp once)
            (split_words (value :: later) there)
    · rename_i apart
      split at same
      · rename_i inside
        simp only [bind, Except.bind] at same
        split at same
        · cases same
        · rename_i pair there
          split at same
          · cases same
          · rename_i once
            cases same
            exact .option (List.contains_iff_mem.mp inside)
              (Option.not_isSome_iff_eq_none.mp once) (split_words later there)
      · rename_i no
        split at same
        · cases same
        · rename_i plain
          simp only [bind, Except.bind] at same
          split at same
          · cases same
          · rename_i pair there
            cases same
            exact .other (fun inside => no (List.contains_iff_mem.mpr inside))
              (fun inside => apart (List.contains_iff_mem.mpr inside)) (by simpa using plain)
              (split_words (value :: later) there)

/-- What is not among a command's options + flags is never there. -/
theorem words_known {known alone words others : List String} {said : List (String × String)}
    (means : Words known alone words said others) {name value : String}
    (there : said.lookup name = some value) : name ∈ known ++ alone := by
  induction means with
  | nothing => cases there
  | option member _ _ more =>
    rw [List.lookup_cons] at there
    split at there
    · rename_i same
      cases beq_iff_eq.mp same
      exact List.mem_append_left _ member
    · exact more there
  | flag member _ _ more =>
    rw [List.lookup_cons] at there
    split at there
    · rename_i same
      cases beq_iff_eq.mp same
      exact List.mem_append_right _ member
    · exact more there
  | other _ _ _ _ more => exact more there

theorem number_says {text : String} {most n : Nat} (same : Command.number text most = some n) :
    1 ≤ n ∧ n ≤ most ∧ text = toString n := by
  rw [Command.number] at same
  split at same
  · split at same
    · cases same
    · rename_i some_
      split at same
      · rename_i fine
        cases same
        exact ⟨Nat.pos_of_ne_zero some_, fine.1, fine.2.symm⟩
      · cases same
  · cases same

/-! ## Axioms -/

theorem readName_says {text : String} {name : Lean.Name} (same : readName text = some name) :
    Lean.Syntax.decodeNameLit ("`" ++ text) = some name ∧ name ≠ .anonymous := by
  rw [readName] at same
  split at same
  · cases same
  · cases same
  · rename_i other there
    cases same
    exact ⟨there, fun bad => other bad⟩

theorem writtenName_says {name : Lean.Name} {text : String} (same : writtenName name = some text) :
    text.toName = name := by
  rw [writtenName] at same
  split at same
  · rename_i back
    cases same
    exact back
  · cases same

theorem guard_says {p : Prop} [Decidable p] {done : Unit}
    (same : (guard p : Option Unit) = some done) : p := by
  by_cases holds : p
  · exact holds
  · simp [guard, holds] at same

theorem axiomItem_says {item text : String} (same : axiomItem item = some text) :
    Lean.Syntax.decodeNameLit ("`" ++ item) = some text.toName ∧ text.toName ≠ ``sorryAx := by
  rw [axiomItem] at same
  obtain ⟨name, read_, same⟩ := Option.bind_eq_some_iff.mp same
  obtain ⟨_, fine, same⟩ := Option.bind_eq_some_iff.mp same
  rw [writtenName_says same]
  exact ⟨(readName_says read_).1, guard_says fine⟩

theorem items_say : ∀ {items texts : List String}, items.mapM axiomItem = some texts →
    items.map (fun item => Lean.Syntax.decodeNameLit ("`" ++ item)) =
      (texts.map String.toName).map some ∧ ``sorryAx ∉ texts.map String.toName
  | [], texts, same => by
    cases Option.some.inj same
    exact ⟨rfl, List.not_mem_nil⟩
  | item :: items, texts, same => by
    rw [List.mapM_cons] at same
    obtain ⟨text, one, same⟩ := Option.bind_eq_some_iff.mp same
    obtain ⟨others, rest, same⟩ := Option.bind_eq_some_iff.mp same
    cases Option.some.inj same
    obtain ⟨decoded, fine⟩ := axiomItem_says one
    obtain ⟨more, fines⟩ := items_say rest
    refine ⟨by rw [List.map_cons, decoded, more, List.map_cons, List.map_cons], fun bad => ?_⟩
    rcases List.mem_cons.mp bad with bad | bad
    · exact fine bad.symm
    · exact fines bad

theorem axiomList_permits {said : List (String × String)} {axioms : List String}
    (same : axiomList ((said.lookup "--axioms").getD standardAxioms) = some axioms) :
    Permitted said axioms := by
  change axiomList ((said.lookup "--axioms").getD "propext,Classical.choice,Quot.sound") = _ at same
  rw [axiomList] at same
  split at same
  · rename_i empty
    cases same
    refine ⟨[], List.not_mem_nil, by simp, ?_⟩
    rw [String.isEmpty_iff.mp empty]
    rfl
  · rename_i some_
    obtain ⟨texts, items, same⟩ := Option.map_eq_some_iff.mp same
    subst same
    obtain ⟨more, fine⟩ := items_say items
    refine ⟨texts.map String.toName, fine, fun name => ?_, ?_⟩
    · simp only [List.mem_map, List.mem_eraseDups]
    · rw [← more]
      split
      · rename_i empty
        exact absurd (String.isEmpty_iff.mpr empty) some_
      · rfl

/-! ## The caller's side of a re-check -/

/-- What the options say of it. -/
def Asked (said : List (String × String)) : Option Challenge → Prop
  | none => said.lookup "--challenge" = none
  | some challenge => said.lookup "--challenge" = some challenge.file ∧
      said.lookup "--theorem" = challenge.name ∧ Permitted said challenge.axioms

theorem challenge_asked {said : List (String × String)} {challenge : Option Challenge}
    (same : Command.challenge said = .ok challenge) : Asked said challenge := by
  rw [Command.challenge] at same
  split at same
  · rename_i none_ _
    cases same
    exact none_
  · cases same
  · rename_i file some_
    split at same
    · cases same
    · rename_i axioms list
      cases same
      exact ⟨some_, rfl, axiomList_permits list⟩

/-! ## The commands -/

/-- What was read = what the words say. -/
def Means (args : List String) : Command → Option String → Prop
  | .lookup keys challenge, profile => ∃ said, Line args "lookup" said [] ∧
      profile = said.lookup "--profile" ∧ Asked said challenge ∧
      (challenge.isSome → said.lookup "--digest" = none) ∧ (challenge = none → keys ≠ []) ∧
      keys = [("--spec", "spec_id"), ("--sha256", "artifact_sha256"),
        ("--digest", "statement_digest")].filterMap fun (option, key) =>
          (said.lookup option).map fun text => (key, text)
  | .fetch what revision folder, profile => ∃ said, Line args "fetch" said [what] ∧
      profile = none ∧ said.lookup "-o" = some folder ∧
      said.lookup "--revision" = revision.map toString ∧
      (Fvapi.Wire.HasShape (.scalar .sha256) (.str what) ∧ revision = none ∨
        ¬ Fvapi.Wire.HasShape (.scalar .sha256) (.str what) ∧
          Fvapi.Wire.HasShape (.scalar .ident) (.str what))
  | .verify folder challenge whole, profile => ∃ said, Line args "verify" said [folder] ∧
      profile = said.lookup "--profile" ∧ Asked said (some challenge) ∧
      whole = said.lookup "--export"
  | .check one, profile => ∃ said, Line args "check" said [one.id, one.file] ∧
      profile = said.lookup "--profile" ∧ said.lookup "--spec" = some one.spec ∧
      said.lookup "--revision" = some (toString one.revision) ∧
      Fvapi.Wire.HasShape (.scalar .ident) (.str one.id) ∧
      Fvapi.Wire.HasShape (.scalar .ident) (.str one.spec) ∧
      one.axioms.isSome = (said.lookup "--verify").isSome ∧
      (∀ axioms, one.axioms = some axioms → Permitted said axioms) ∧
      (one.certified = true ↔ (said.lookup "--verify").isSome = true ∨
        (said.lookup "--require-certificate").isSome = true)

theorem check_means {words : List String} {command : Command} {profile : Option String}
    (same : Command.read ("check" :: words) = .ok (command, profile)) :
    Means ("check" :: words) command profile := by
  rw [Command.read] at same
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at same
  split at same
  · cases same
  · rename_i pair there
    obtain ⟨said, others⟩ := pair
    dsimp only at same
    split at same
    · rename_i id file
      split at same
      · rename_i spec spec_
        split at same
        · rename_i ids
          split at same
          · rename_i revision number_
            split at same
            · cases same
            · split at same
              · rename_i axioms list
                cases same
                obtain ⟨text, revision_, says⟩ := Option.bind_eq_some_iff.mp number_
                obtain ⟨-, -, rfl⟩ := number_says says
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ids
                refine ⟨said, ⟨words, rfl, split_words words there⟩, rfl, spec_, revision_,
                  of_decide_eq_true ids.1, of_decide_eq_true ids.2, ?_, fun one is => ?_, by simp⟩
                · dsimp only
                  cases (said.lookup "--verify").isSome <;> rfl
                · dsimp only at is
                  split at is
                  · cases is
                    exact axiomList_permits list
                  · cases is
              · cases same
          · cases same
        · cases same
      · cases same
    · cases same

theorem read_means {args : List String} {command : Command} {profile : Option String}
    (same : Command.read args = .ok (command, profile)) : Means args command profile := by
  rw [Command.read.eq_def] at same
  split at same
  · rename_i words
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at same
    split at same
    · cases same
    · rename_i pair there
      obtain ⟨said, others⟩ := pair
      dsimp only at same
      split at same
      · rename_i empty
        split at same
        · split at same
          · cases same
          · rename_i asked
            split at same
            · cases same
            · rename_i alone
              split at same
              · cases same
              · split at same
                · cases same
                · rename_i some_
                  cases same
                  cases List.isEmpty_iff.mp empty
                  exact ⟨said, ⟨words, rfl, split_words words there⟩, rfl, challenge_asked asked,
                    fun brings => Option.not_isSome_iff_eq_none.mp fun both => alone ⟨brings, both⟩,
                    fun none_ no => some_ ⟨by rw [none_]; rfl, List.isEmpty_iff.mpr no⟩, rfl⟩
        · cases same
      · cases same
  · rename_i words
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at same
    split at same
    · cases same
    · rename_i pair there
      obtain ⟨said, others⟩ := pair
      dsimp only at same
      split at same
      · rename_i what
        split at same
        · rename_i given
          split at same
          · rename_i kind
            have kind := (Bool.or_eq_true ..).mp kind
            split at same
            · rename_i none_
              split at same
              · cases same
              · cases same
                exact ⟨said, ⟨words, rfl, split_words words there⟩, rfl, given, none_,
                  (Classical.em _).imp (⟨·, rfl⟩) fun no => ⟨no, of_decide_eq_true
                    (kind.resolve_left fun sha => no (of_decide_eq_true sha))⟩⟩
            · rename_i some_
              split at same
              · cases same
              · rename_i says
                split at same
                · cases same
                · rename_i both
                  cases same
                  obtain ⟨-, -, rfl⟩ := number_says says
                  exact ⟨said, ⟨words, rfl, split_words words there⟩, rfl, given, some_, .inr
                    ⟨fun sha => both ⟨decide_eq_true sha, rfl⟩,
                      of_decide_eq_true (kind.resolve_left fun sha => both ⟨sha, rfl⟩)⟩⟩
          · cases same
        · cases same
      · cases same
  · rename_i words
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at same
    split at same
    · cases same
    · rename_i pair there
      obtain ⟨said, others⟩ := pair
      dsimp only at same
      split at same
      · split at same
        · cases same
        · split at same
          · rename_i asked
            cases same
            exact ⟨said, ⟨words, rfl, split_words words there⟩, rfl, challenge_asked asked, rfl⟩
          · cases same
      · cases same
  · exact check_means same
  · cases same

end FvapiProof.Client
