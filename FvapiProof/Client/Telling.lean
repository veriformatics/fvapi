import FvapiProof.Client.Judging
import FvapiProof.Client.Opened

/-! What a run may tell; the caller's statement + his keys, a miss without the key (contract U9 A2,
D2, E1). -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes Bundle)
open Fvapi.Json (Value)
open Fvapi.Client FvapiSpec.Client

/-! ## What a run may tell -/

/-- What is claimed of a pass (`FvapiSelf.Client.Passes`). -/
def Rests (hash : Bytes → String) (args : List String) (log : Log) (told : Told) : Prop :=
  ∀ judged, judgement told = some judged → judged.causes = [] → ∃ said, ∃ case : Case,
    case.From hash args log told said ∧ case.Stands hash log said judged.kernels ∧
      case.Report hash said judged

/-- What is claimed of a pass on a checker's answer (`FvapiSelf.Client.Certifies`). -/
def Certain (hash : Bytes → String) (args : List String) (log : Log) (told : Told) : Prop :=
  ∀ one recheck, told = .checked one → one.recheck = some recheck → recheck.judged.causes = [] →
    ∃ said, ∃ case : Certified, case.Stands hash args log said one.answer recheck.judged.kernels ∧
      case.Report hash log one.answer one.path recheck

def Good (hash : Bytes → String) (args : List String) (log : Log) (told : Told) : Prop :=
  Right hash args log told ∧ Rests hash args log told ∧ Certain hash args log told

variable {hash : Bytes → String} {args : List String} {now : Log} {settings : Settings}
  {said : Options} {variables : Variables} {option : Option String} {service : Service}

theorem Plain.good {log : Log} {told : Told} (plain : Plain told) : Good hash args log told := by
  cases told with
  | found | fetched | missed | verdict | checked => exact plain.elim
  | _ => exact ⟨trivial, fun _ bad => (by cases bad), fun _ _ bad => by cases bad⟩

theorem mismatched_good {log : Log} (why : String) : Good hash args log (mismatched why) :=
  ⟨trivial, fun _ is none_ => (by cases is; cases none_), fun _ _ bad => by cases bad⟩

/-! ## The caller's statement -/

theorem installed_leads (clean : Clean hash args service now)
    (known : Known hash service now option settings variables) :
    Leads hash args service now (installed settings) fun log release => Installed log release := by
  rw [installed]
  have lean := known.release
  cases found : settings.release with
  | some release =>
    rw [found] at lean
    obtain ⟨path, named, there⟩ := lean
    exact leads_pure clean ⟨variables, known.there, by rw [named]; exact there⟩
  | none =>
    rw [found] at lean
    refine leads_put ⟨variables, known.there, lean⟩ clean fun answer clean => ?_
    cases answer with
    | ok release =>
      refine leads_pure clean ⟨variables, List.mem_append_left _ known.there, ?_⟩
      rw [show variables.lookup "FVAPI_LEAN_SYSROOT" = none from lean]
      exact last_mem
    | error why => exact leads_stop clean trivial

theorem stating_leads {command : String} {others : List String} {challenge : Challenge}
    (clean : Clean hash args service now) (line : Line args command said others)
    (known : Known hash service now option settings variables)
    (asked : Asked said (some challenge)) :
    Leads hash args service now (stating settings challenge) fun log own => Owns log said own := by
  obtain ⟨file, name, permitted⟩ := asked
  rw [stating]
  refine leads_bind (installed_leads clean known) fun log release more clean installed_ => ?_
  refine leads_put ⟨installed_, command, said, others, line, file, name⟩ clean
    fun answer clean => ?_
  cases answer with
  | ok stated =>
    refine leads_pure clean {
      file
      permitted
      stated := ?_
      release := Installed.mono installed_ (List.subset_append_left _ _) }
    rw [name]
    exact last_mem
  | error => exact leads_stop clean trivial

/-- What he brings for a re-check, by the log. -/
def Brings (log : Log) (said : Options) : Option Own → Prop
  | none => said.lookup "--challenge" = none
  | some own => Owns log said own

theorem Brings.mono {first second : Log} {own : Option Own} (brings : Brings first said own)
    (inside : first ⊆ second) : Brings second said own := by
  cases own with
  | none => exact brings
  | some own =>
    exact {
      file := brings.file
      permitted := brings.permitted
      stated := inside brings.stated
      release := Installed.mono brings.release inside }

theorem statingAny_leads {command : String} {others : List String} {challenge : Option Challenge}
    (clean : Clean hash args service now) (line : Line args command said others)
    (known : Known hash service now option settings variables) (asked : Asked said challenge) :
    Leads hash args service now (statingAny settings challenge)
      fun log own => Brings log said own := by
  cases challenge with
  | none => exact leads_pure clean asked
  | some challenge =>
    exact leads_bind (stating_leads clean line known asked) fun _ _ _ clean owns =>
      leads_pure clean owns

/-! ## A lookup -/

theorem keys_known {log : Log} {challenge : Option Challenge} {own : Option Own}
    {keys : List (String × String)} (asked : Asked said challenge)
    (alone : challenge.isSome → said.lookup "--digest" = none)
    (some_ : challenge = none → keys ≠ [])
    (named : keys = [("--spec", "spec_id"), ("--sha256", "artifact_sha256"),
      ("--digest", "statement_digest")].filterMap fun (option, key) =>
        (said.lookup option).map fun text => (key, text)) (brings : Brings log said own) :
    Keys log said (keys ++ (own.map fun one => ("statement_digest", one.stated.digest)).toList) ∧
      keys ++ (own.map fun one => ("statement_digest", one.stated.digest)).toList ≠ [] := by
  cases own with
  | none =>
    have none_ : said.lookup "--challenge" = none := brings
    rw [Option.map_none, Option.toList_none, List.append_nil]
    refine ⟨by simpa only [Keys, none_] using named, some_ ?_⟩
    cases challenge with
    | none => rfl
    | some challenge =>
      have file := asked.1
      rw [none_] at file
      cases file
  | some own =>
    have owns : Owns log said own := brings
    refine ⟨?_, by simp⟩
    simp only [Keys, owns.file]
    refine ⟨alone ?_, own.release, own.stated, owns.stated, by rw [named]; rfl⟩
    cases challenge with
    | none =>
      have file := owns.file
      rw [show said.lookup "--challenge" = none from asked] at file
      cases file
    | some => rfl

theorem holds_has {entry : Value} {keys : List (String × String)} (fine : holds entry keys = true) :
    ∀ key ∈ keys, Has entry key.1 key.2 := by
  rintro ⟨name, text⟩ inside
  have one := List.all_eq_true.mp fine _ inside
  dsimp only at one
  rw [Has]
  split at one
  · rename_i same
    simp only [same, ↓reduceIte]
    rw [← same]
    exact of_decide_eq_true one
  · rename_i other
    simp only [other, ↓reduceIte]
    obtain ⟨target, member, has⟩ := List.any_eq_true.mp one
    rw [targetsOf] at member
    cases all : (entry.get? "targets").bind Value.asArr? with
    | none =>
      rw [all] at member
      cases member
    | some targets =>
      rw [all] at member
      obtain ⟨value, there, array⟩ := Option.bind_eq_some_iff.mp all
      cases value <;> cases array
      exact ⟨targets, there, target, member, of_decide_eq_true has⟩

theorem text_says {value : Value} {name text : String} (same : textAt value name = text)
    (some_ : text ≠ "") : value.get? name = some (.str text) := by
  rw [textAt] at same
  cases there : value.get? name with
  | none =>
    rw [there] at same
    exact absurd same.symm some_
  | some child =>
    rw [there] at same
    cases child with
    | str own =>
      cases same
      rfl
    | null | bool | int | arr | obj => exact absurd same.symm some_

theorem mapped_get {f : String × Value → String × Value} (keeps : ∀ one, (f one).1 = one.1)
    (members : List (String × Value)) (name : String) :
    (Value.obj (members.map f)).get? name =
      ((members.find? (·.1 == name)).map f).map (·.2) := by
  rw [Value.get?, List.find?_map]
  congr 3
  funext one
  simp [keeps]

theorem scrubbed_says {service : Service} {own : Value} {detail : String}
    (there : own.get? "detail" = some (.str detail)) (name : String) :
    (Heard.scrubbed service own).get? name = if name ≠ "detail" then own.get? name else
      some (.str (if (detail.splitOn service.key).length = 1 then detail else "")) := by
  cases own with
  | null | bool | int | str | arr => cases there
  | obj members =>
    rw [Heard.scrubbed, mapped_get (fun one => by split <;> rfl)]
    split
    · rename_i other
      rw [Value.get?]
      cases found : members.find? (·.1 == name) with
      | none => rfl
      | some one =>
        have key : one.1 = name := by simpa using List.find?_some found
        simp only [Option.map_some]
        split
        · exact absurd key.symm other
        · rfl
    · rename_i same
      cases Classical.not_not.mp same
      rw [Value.get?] at there
      cases found : members.find? (·.1 == "detail") with
      | none =>
        rw [found] at there
        cases there
      | some one =>
        have key : one.1 = "detail" := by simpa using List.find?_some found
        rw [found] at there
        obtain ⟨first, second⟩ := one
        cases key
        cases there
        simp [Heard.leaks]

end FvapiProof.Client
