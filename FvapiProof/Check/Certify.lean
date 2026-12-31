import FvapiProof.Client.Judging
import FvapiSelf.Check

/-! How a verdict is known + what stands behind a certificate's name (contract
`docs/contracts/U10-check.md` C, D; claim `Labels`). -/
namespace FvapiProof.Check

open Fvapi.Check Fvapi.Client
open Fvapi.Json (Value)
open Fvapi.Verify (Profile)
open FvapiSpec.Check
open FvapiProof.Client

/-! ## The word for it -/

theorem hex_iff {text : String} :
    Fvapi.Wire.ScalarAccepts .sha256 (.str text) ↔ FvapiSpec.Store.Hex 64 text := by
  have same : FvapiSpec.Store.lowerHex =
      fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') := by
    funext c
    exact Bool.or_comm ..
  change text.utf8ByteSize = 64 ∧ text.toList.all (fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) = true ↔ _
  rw [FvapiSpec.Store.Hex, same]

theorem refusal_iff {cause : String} : refusals.contains cause = true ↔ Refusal cause := by
  simp [refusals, Refusal]

theorem known_by (tried : Option Tried) : KnownBy tried (knownBy tried) := by
  cases tried with
  | none => exact .nothing
  | some one =>
    rw [knownBy]
    split
    · rename_i bad
      obtain ⟨cause, inside, is⟩ := List.any_eq_true.mp bad
      exact .refused inside (refusal_iff.mp is)
    · rename_i fine
      have none_ : ∀ cause ∈ one.causes, ¬Refusal cause := fun cause inside is =>
        fine (List.any_eq_true.mpr ⟨cause, inside, refusal_iff.mpr is⟩)
      split
      · rename_i sha256 causes name
        split
        · rename_i hex
          exact .certificate causes name (hex_iff.mp hex)
        · rename_i no
          refine .unsettled none_ fun ⟨_, other, there, hex⟩ => ?_
          rw [name] at there
          cases there
          exact no (hex_iff.mpr hex)
      · rename_i no
        exact .unsettled none_ fun ⟨causes, sha256, there, _⟩ => no _ causes there

theorem known_once {tried : Option Tried} {one two : Known} (first : KnownBy tried one)
    (second : KnownBy tried two) : one = two := by
  cases first with
  | nothing =>
    cases second
    rfl
  | refused inside is => cases second with
    | refused => rfl
    | certificate none_ =>
      rw [none_] at inside
      cases inside
    | unsettled no => exact absurd is (no _ inside)
  | certificate none_ there hex => cases second with
    | refused inside =>
      rw [none_] at inside
      cases inside
    | certificate _ again =>
      rw [there] at again
      cases again
      rfl
    | unsettled _ no => exact absurd ⟨none_, _, there, hex⟩ no
  | unsettled no other => cases second with
    | refused inside is => exact absurd is (no _ inside)
    | certificate none_ there hex => exact absurd ⟨none_, _, there, hex⟩ other
    | unsettled => rfl

/-! ## One certificate -/

theorem refusal_noes {cause : String} : Refusal cause ↔ cause ∈ noes := by
  simp only [Refusal, noes, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun one => one.elim (.inr ∘ .inr) fun one => one.elim .inl (.inr ∘ .inl),
    fun one => one.elim (.inr ∘ .inl) fun one => one.elim (.inr ∘ .inr) .inl⟩

theorem text_no_refusal {cause : Unmade} (no : cause ≠ .mismatch) : ¬Refusal cause.text := by
  cases cause <;> simp_all [Unmade.text, Refusal]

theorem place_no_refusal (why : String) : ¬Refusal ("certificate_" ++ why) := by
  have at_ (other : String) (bad : "certificate_" ++ why = other) :
      other.toList.take 2 = ['c', 'e'] := by
    rw [← bad, String.toList_append]
    rfl
  rintro (bad | bad | bad)
  · exact absurd (at_ _ bad) (by decide)
  · exact absurd (at_ _ bad) (by decide)
  · exact absurd (at_ _ bad) (by decide)

theorem within_ids (profile : Profile) (left : Nat) :
    (within profile left).kernels.map (·.id) = profile.kernels.map (·.id) := by
  simp [within, Function.comp_def]

theorem name_spelled (read_ : Lean.Syntax.decodeNameLit ("`" ++ certificateName) =
    some `FvapiCertificate.answer) (spelled : certificateName.toName = `FvapiCertificate.answer) :
    readName certificateName = some certificateName.toName := by
  rw [readName, read_, spelled]

/-- What is claimed of a run by its log + its end. -/
def Ends (state : String) (profile : Profile) (errand : Errand) (input : ByteArray)
    (verdict : FvapiKit.Verdict) (output : Value) (log : FvapiSpec.Client.Log) :
    Except Told (Except (List String) String) → Prop
  | .error _ => False
  | .ok result => (∀ sha256, result = .ok sha256 → ∃ trial runs,
        Backed state profile errand input verdict output log sha256 trial runs) ∧
      (∀ causes, result = .error causes → causes ≠ [] ∧ ∀ cause, Refusal cause →
        (cause ∈ causes ↔ Refused state profile errand input verdict output log cause)) ∧
      (Willing errand log → ∃ sha256, result = .ok sha256)

section

variable {state : String} {profile : Profile} {errand : Errand} {input : ByteArray}
  {verdict : FvapiKit.Verdict} {output : Value} {log : FvapiSpec.Client.Log}

/-- One word that is no refusal, where no checker was asked + the world did not do its part. -/
theorem ends_word {cause : String} (no : ¬Refusal cause)
    (quiet : ∀ one ∈ log, ∀ order, one.question ≠ .check order) (other : ¬Willing errand log) :
    Ends state profile errand input verdict output log (.ok (.error [cause])) := by
  refine ⟨fun _ bad => (by cases bad), fun causes is => ?_, fun willing => absurd willing other⟩
  cases is
  refine ⟨List.cons_ne_nil _ _, fun one refuses => ⟨fun inside =>
    absurd (List.mem_singleton.mp inside ▸ refuses) no, ?_⟩⟩
  rintro ⟨_, _, _, order, _, rest, rfl, _, _, inside, _⟩
  exact absurd rfl (quiet _ (.tail _ (.tail _ inside)) order)

/-- What the world has to have said of the maker's work. -/
theorem willing_made {wanted : Answering} {source release : String} {ready : Ready} {whole : Sum}
    {rest : FvapiSpec.Client.Log}
    (willing : Willing errand (⟨.certify wanted source profile release, (ready, whole)⟩ :: rest)) :
    ∃ made, ready = ⟨.ok made, [], []⟩ ∧ ∃ one, whole = some one ∧ one.2 ≤ 16777216 := by
  obtain ⟨made, one, _, _, _, _, _, small, _, _, _, _, all⟩ := willing
  have first := all _ (.head _)
  simp only [Prod.mk.injEq] at first
  exact ⟨made, first.1, one, first.2, small⟩

theorem certify_quiet {wanted : Answering} {source release : String} {ready : Ready} {whole : Sum} :
    ∀ one ∈ ([] ++ [⟨.certify wanted source profile release, (ready, whole)⟩] :
      FvapiSpec.Client.Log), ∀ order, one.question ≠ .check order := by
  intro one inside order bad
  cases List.mem_singleton.mp inside
  cases bad

variable {ready : Ready} {whole : String × Nat} {now : Nat}

/-- A no is a no of this very log. -/
theorem refused_iff (made : ready.made.toOption.isSome) (early : now < errand.until')
    {rest : FvapiSpec.Client.Log} {cause : String} :
    Refused state profile errand input verdict output (Ordered state profile errand input verdict
        output ready whole :: ⟨.clock, now⟩ :: rest) cause ↔
      ∃ order checks, ⟨.check order, checks⟩ ∈ rest ∧
        order.profile = within profile (errand.until' - now) ∧ order.sha256 = whole.1 ∧
          FvapiSpec.Client.Denies (within profile (errand.until' - now)) checks cause := by
  constructor
  · rintro ⟨_, _, _, order, checks, _, is, _, _, inside, name, cut_, denies⟩
    cases is
    rw [cut_] at denies
    exact ⟨order, checks, inside, cut_, name, denies⟩
  · rintro ⟨order, checks, inside, cut_, name, denies⟩
    refine ⟨ready, whole, now, order, checks, rest, rfl, made, early, inside, name, cut_, ?_⟩
    rw [cut_]
    exact denies

/-- What a judgement is made with. -/
def beginning (profile : Profile) (whole : String × Nat) : Judged := {
  causes := []
  name := some certificateName
  whole := some whole
  profile := some (profile.id, "sha256:" ++ profile.comparator.sha256) }

/-- A willing world gives no cause. -/
theorem willing_judged
    (rule : FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)))
    {result : Except Told Judged} {rest : FvapiSpec.Client.Log}
    (run : FvapiSpec.Client.Runs (judging (within profile (errand.until' - now))
      (some (profile.kernels.length + 1)) errand.release certificateName usualAxioms whole
        (beginning profile whole) ready) log result)
    (willing : Willing errand (Ordered state profile errand input verdict output ready whole ::
      ⟨.clock, now⟩ :: (log ++ rest))) : ∃ judged, result = .ok judged ∧ judged.causes = [] := by
  obtain ⟨made, whole', sums, named, read_, spelled, permits, _, there, challenge, canary, orders,
    all⟩ := willing
  rw [named] at read_ spelled
  have first : (ready, some whole) = (⟨.ok made, [], []⟩, some whole') := all _ (.head _)
  cases first
  refine judging_yields (now := [⟨.clock, now⟩]) (within_ids profile (errand.until' - now) ▸ rule)
    (name_spelled read_ spelled) named permits there challenge canary orders log _ run
      (fun one inside => ?_) fun one inside order => ?_
  · rcases List.mem_append.mp inside with inside | inside
    · exact .inl inside
    · have good := all one (.tail _ (.tail _ (List.mem_append_left _ inside)))
      refine .inr ?_
      obtain ⟨question, answer⟩ := one
      cases question <;> first | exact good | trivial
  · cases List.mem_singleton.mp inside
    exact ⟨nofun, nofun⟩

/-- The certificate did not get its place: nobody has said no to it. -/
theorem placed_ends (made : ready.made.toOption.isSome) (early : now < errand.until')
    {cause : String} {there : Except String Sum} (no : ¬Refusal cause)
    (other : there ≠ .ok (some whole))
    (nos : ∀ word ∈ noes, ¬ ∃ order checks, ⟨.check order, checks⟩ ∈ log ∧
      order.profile = within profile (errand.until' - now) ∧ order.sha256 = whole.1 ∧
        FvapiSpec.Client.Denies (within profile (errand.until' - now)) checks word) :
    Ends state profile errand input verdict output
      (Ordered state profile errand input verdict output ready whole :: ⟨.clock, now⟩ ::
        (log ++ [⟨.place state whole.1, there⟩])) (.ok (.error [cause])) := by
  refine ⟨fun _ bad => (by cases bad), fun causes is => ?_, fun willing => ?_⟩
  · cases is
    refine ⟨List.cons_ne_nil _ _, fun one refuses => ⟨fun inside =>
      absurd (List.mem_singleton.mp inside ▸ refuses) no, fun bad => ?_⟩⟩
    obtain ⟨order, checks, inside, rest⟩ := (refused_iff made early).mp bad
    rcases List.mem_append.mp inside with inside | inside
    · exact (nos one (refusal_noes.mp refuses) ⟨order, checks, inside, rest⟩).elim
    · cases List.mem_singleton.mp inside
  · obtain ⟨_, whole', _, _, _, _, _, _, _, _, _, _, all⟩ := willing
    have first : (ready, some whole) = (_, some whole') := all _ (.head _)
    have last : there = .ok (some whole') :=
      all ⟨.place state whole.1, there⟩ (.tail _ (.tail _ (List.mem_append_right _ (.head _))))
    cases first
    exact absurd last other

/-- Where the maker made something, a judgement comes to its end. -/
theorem judging_ends {jobs : Option Nat} {release name : String} {permitted : List String}
    {start : Judged} {before : FvapiSpec.Client.Log} (made : ready.made.toOption.isSome) :
    After (judging profile jobs release name permitted whole start ready) before
      fun _ result => ∃ judged, result = .ok judged := by
  obtain ⟨made_, problems, causes⟩ := ready
  cases made_ with
  | error => cases made
  | ok made_ =>
    rw [judging]
    dsimp only
    repeat' first
      | exact after_pure.mpr ⟨_, rfl⟩
      | refine after_step.mpr fun _ => ?_
      | split

/-- Behind the clock, where there is time left. -/
theorem behind_ends
    (rule : FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)))
    (made : ready.made.toOption.isSome) (problems : ready.problems = [])
    (causes : ready.causes = []) (small : whole.2 ≤ 16777216) (early : now < errand.until') :
    After (do
      let judged ← judging (within profile (errand.until' - now))
        (some (profile.kernels.length + 1)) errand.release certificateName usualAxioms whole
          (beginning profile whole) ready
      unless judged.causes.isEmpty do return .error judged.causes
      match ← Flow.put (.place state whole.1) with
      | .error why => return .error ["certificate_" ++ why]
      | .ok there =>
        if there = some whole then return .ok whole.1 else return .error ["certificate_changed"])
      [Ordered state profile errand input verdict output ready whole, ⟨.clock, now⟩]
      (Ends state profile errand input verdict output) := by
  refine after_bind.mpr fun log result run => ?_
  obtain ⟨-, holds⟩ := judging_goes (earlier := [])
    (first := fun ready => [Ordered state profile errand input verdict output ready whole,
      ⟨.clock, now⟩]) rfl (within_ids profile (errand.until' - now) ▸ rule) rfl rfl rfl log result
      run
  obtain ⟨judged, rfl⟩ := judging_ends (before := []) made log result run
  obtain ⟨more, grown, four, nos⟩ := holds.noes made problems causes
  cases List.append_cancel_left grown
  change After _ (Ordered state profile errand input verdict output ready whole ::
    ⟨.clock, now⟩ :: log) _
  dsimp only
  split
  · rename_i none_
    have none_ := List.isEmpty_iff.mp none_
    obtain ⟨trial, name, permitted, profile_, release, whole_, stands, -⟩ := holds.clear none_
    have nobody : ∀ word ∈ noes, ¬ ∃ order checks, ⟨.check order, checks⟩ ∈ log ∧
        order.profile = within profile (errand.until' - now) ∧ order.sha256 = whole.1 ∧
          FvapiSpec.Client.Denies (within profile (errand.until' - now)) checks word :=
      fun word one bad => by
        have := (nos word one).mpr bad
        rw [none_] at this
        cases this
    refine after_step.mpr fun there => ?_
    split
    · exact after_pure.mpr (placed_ends made early (place_no_refusal _) nofun nobody)
    · rename_i there
      split
      · rename_i is
        subst is
        refine after_pure.mpr
          ⟨fun sha256 its => ?_, fun _ bad => (by cases bad), fun _ => ⟨_, rfl⟩⟩
        cases its
        refine ⟨trial, judged.kernels, {
          name
          permitted
          release
          whole := by
            rw [whole_]
            exact ⟨rfl, small⟩
          steps := by simp [four none_]
          log := ⟨_, now, early, profile_, by rw [whole_], ?_⟩ }⟩
        rw [whole_]
        exact stands
      · rename_i other
        exact after_pure.mpr (placed_ends made early (by simp [Refusal])
          (fun bad => other (Except.ok.inj bad)) nobody)
  · rename_i some_
    have some_ : judged.causes ≠ [] := fun bad => some_ (List.isEmpty_iff.mpr bad)
    refine after_pure.mpr ⟨fun _ bad => (by cases bad), fun causes its => ?_, fun willing => ?_⟩
    · cases its
      exact ⟨some_, fun cause is =>
        (nos cause (refusal_noes.mp is)).trans (refused_iff made early).symm⟩
    · obtain ⟨_, is, none_⟩ := willing_judged (rest := []) rule run
        ((List.append_nil log).symm ▸ willing)
      cases is
      exact absurd none_ some_

theorem certifying_ends
    (rule : FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id))) :
    After (certifying state profile errand input verdict output) []
      (Ends state profile errand input verdict output) := by
  rw [certifying]
  refine after_step.mpr fun answer => ?_
  obtain ⟨ready, whole⟩ := answer
  dsimp only
  split
  · rename_i cause why unmade
    refine after_pure.mpr (ends_word ?_ certify_quiet fun willing => ?_)
    · split
      · simp [Refusal]
      · rename_i no
        exact text_no_refusal no
    · obtain ⟨made, rfl, -⟩ := willing_made willing
      cases unmade
  · rename_i made same
    split
    · rename_i free
      split
      · rename_i whole
        split
        · rename_i large
          refine after_pure.mpr (ends_word (by simp [Refusal]) certify_quiet fun willing => ?_)
          obtain ⟨_, -, one, is, small⟩ := willing_made willing
          cases is
          exact absurd small (Nat.not_le_of_lt large)
        · rename_i small
          refine after_step.mpr fun now => ?_
          split
          · rename_i late
            refine after_pure.mpr (ends_word (by simp [Refusal]) ?_ fun willing => ?_)
            · intro one inside order bad
              rcases List.mem_append.mp inside with inside | inside
              · exact certify_quiet one inside order bad
              · cases List.mem_singleton.mp inside
                cases bad
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, all⟩ := willing
              exact absurd (all ⟨.clock, now⟩ (by simp)) (Nat.not_lt_of_le late)
          · rename_i early
            exact behind_ends rule (by rw [same]; rfl) (List.isEmpty_iff.mp free.1) free.2
              (Nat.le_of_not_lt small) (Nat.lt_of_not_le early)
      · rename_i no
        refine after_pure.mpr (ends_word (by simp [Refusal]) certify_quiet fun willing => ?_)
        obtain ⟨_, -, one, is, -⟩ := willing_made willing
        exact no _ is
    · rename_i bound
      refine after_pure.mpr (ends_word (by simp [Refusal]) certify_quiet fun willing => ?_)
      obtain ⟨_, rfl, -⟩ := willing_made willing
      exact bound ⟨rfl, rfl⟩

end

end FvapiProof.Check
