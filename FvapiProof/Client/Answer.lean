import FvapiProof.Bundle.Take
import FvapiProof.Client.Asking

/-! What the wire's tables hold an answer to: a hit + an entry name a bundle, a miss has words
(contract U9 E). -/
namespace FvapiProof.Client

open Fvapi.Client FvapiSpec.Client
open Fvapi.Json (Value)
open Fvapi.Wire (Field Rule Schema)
open FvapiSpec.Wire (FieldsShape ResponseOutcome Shape project projectFields responseTable)

theorem fields_there : ∀ {fields : List Field} {value : Value} {name : String} {kind : Schema},
    FieldsShape fields value → (name, true, kind) ∈ fields →
      ∃ child, value.get? name = some child ∧ Shape kind child
  | (first, _, _) :: _, value, _, _, ⟨holds, more⟩, member => by
    rcases List.mem_cons.mp member with same | member
    · cases same
      cases there : value.get? first with
      | none =>
        rw [there] at holds
        cases holds
      | some child =>
        rw [there] at holds
        exact ⟨child, rfl, holds⟩
    · exact fields_there more member

theorem project_find (value : Value) (name : String) : ∀ (fields : List Field),
    ((projectFields fields value).find? (·.1 == name)).map (·.2) =
      (fields.find? (·.1 == name)).bind fun field => (value.get? name).map (project field.2.2)
  | [] => rfl
  | (first, _, kind) :: rest => by
    rw [projectFields, List.find?_append]
    have more := project_find value name rest
    by_cases same : first = name
    · subst same
      cases there : value.get? first with
      | none => simpa [there] using more
      | some child => simp
    · cases there : value.get? first <;> simpa [same] using more

theorem project_get (fields : List Field) (rules : List Rule) (members : List (String × Value))
    (name : String) : (project (.record fields rules) (.obj members)).get? name =
      (fields.find? (·.1 == name)).bind fun field =>
        ((Value.obj members).get? name).map (project field.2.2) := by
  rw [project, FvapiProof.Bundle.get_object, project_find]

/-- A member that the table of an answer wants is there, as the table has it. -/
theorem outcome_member {route : Fvapi.Wire.Route} {status : Nat} {body : Fvapi.Bundle.Bytes}
    {answer : Value} (outcome : ResponseOutcome route status body (.ok (.json answer)))
    {fields : List Field} {rules : List Rule} {name : String} {kind : Schema}
    (table : ∀ one, responseTable route status = some one → one.schema = .record fields rules)
    (first : fields.find? (·.1 == name) = some (name, true, kind)) :
    ∃ child, answer.get? name = some (project kind child) ∧ Shape kind child := by
  cases outcome with
  | ok _ _ _ found shape =>
    rw [table _ found] at shape ⊢
    obtain ⟨child, there, shaped⟩ := fields_there (FvapiProof.Bundle.record_shape shape)
      (List.mem_of_find?_eq_some first)
    exact ⟨child, by rw [project_get, first, there]; rfl, shaped⟩

theorem answer_outcome {log : Log} {service : Service} {request : Request} {status : Nat}
    {response : Fvapi.Wire.Response} (answers : Answers log service request status response) :
    ∃ body, ResponseOutcome request.route status body (.ok response) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, body, _, _, _, outcome⟩ := answers
  exact ⟨body, outcome⟩

/-- A hit, an entry, a checker's answer speak of a bundle by its SHA-256. -/
theorem answer_bundle {log : Log} {service : Service} {request : Request} {answer : Value}
    (route : request.route = .lookup ∨ request.route = .entry ∨ request.route = .check)
    (answers : Answers log service request 200 (.json answer)) :
    ∃ said name, answer.get? "bundle" = some said ∧ said.get? "sha256" = some (.str name) ∧
      Sha256 name := by
  obtain ⟨body, outcome⟩ := answer_outcome answers
  have there : ∃ child, answer.get? "bundle" = some (project FvapiSpec.Wire.bundleRef child) ∧
      Shape FvapiSpec.Wire.bundleRef child := by
    rcases route with route | route | route
    · rw [route] at outcome
      exact outcome_member outcome (fun one found => by cases Option.some.inj found; rfl) rfl
    · rw [route] at outcome
      exact outcome_member outcome (fun one found => by cases Option.some.inj found; rfl) rfl
    · rw [route] at outcome
      exact outcome_member outcome (fun one found => by cases Option.some.inj found; rfl) rfl
  obtain ⟨child, there, shape⟩ := there
  cases child with
  | obj members =>
    obtain ⟨text, named, shaped⟩ := fields_there (name := "sha256")
      (FvapiProof.Bundle.record_shape shape) (.head _)
    cases text with
    | str name =>
      exact ⟨_, name, there, (project_get _ _ members _).trans (by rw [named]; rfl), shaped⟩
    | null | bool | int | arr | obj => exact shaped.elim
  | null | bool | int | str | arr => exact shape.elim

/-- How much of its specification a checker's answer covers = a word. -/
theorem check_coverage {log : Log} {service : Service} {request : Request} {answer : Value}
    (route : request.route = .check) (answers : Answers log service request 200 (.json answer)) :
    ∃ coverage, answer.get? "coverage" = some (.str coverage) := by
  obtain ⟨body, outcome⟩ := answer_outcome answers
  rw [route] at outcome
  obtain ⟨child, there, shape⟩ := outcome_member (name := "coverage") outcome
    (fun one found => by cases Option.some.inj found; rfl) rfl
  cases child with
  | str coverage => exact ⟨coverage, there⟩
  | null | bool | int | arr | obj => exact shape.elim

/-- A certificate has the name of an object, + only the status that says so has one. -/
theorem certificate_name {log : Log} {service : Service} {request : Request} {answer : Value}
    {name : String} (route : request.route = .check)
    (answers : Answers log service request 200 (.json answer))
    (there : certificate answer = some name) : Sha256 name ∧
      (answer.get? "verification").bind (·.get? "status") = some (.str "kernel_certificate") := by
  obtain ⟨body, outcome⟩ := answer_outcome answers
  rw [route] at outcome
  obtain ⟨child, own, shape⟩ := outcome_member (name := "verification") outcome
    (fun one found => by cases Option.some.inj found; rfl) rfl
  rw [certificate, own, Option.bind_some] at there
  rw [own, Option.bind_some]
  -- Of the three branches one alone has the member.
  have none_ : ∀ {fields : List Field} {rules : List Rule} {members : List (String × Value)},
      fields.find? (·.1 == "certificate") = none →
      ((project (.record fields rules) (.obj members)).get? "certificate").bind
        (·.get? "export_sha256") = none := fun {_ _ members} no => by
    rw [project_get _ _ members, no]
    rfl
  rw [FvapiSpec.Wire.verification, Shape] at shape
  rw [FvapiSpec.Wire.verification, project] at there ⊢
  rw [FvapiSpec.Wire.BranchShape] at shape
  rw [FvapiSpec.Wire.projectBranch] at there ⊢
  split at shape
  · rename_i tag
    rw [ite_eq_left tag] at there ⊢
    cases child with
    | obj members =>
      obtain ⟨certified, sits, shaped⟩ := fields_there (name := "certificate")
        (FvapiProof.Bundle.record_shape shape) (.tail _ (.tail _ (.head _)))
      obtain ⟨status, sits', -⟩ := fields_there (name := "status")
        (FvapiProof.Bundle.record_shape shape) (.head _)
      constructor
      · change (((project (.record _ _) (.obj members)).get? "certificate").bind _).bind _ = _
          at there
        rw [project_get, sits] at there
        cases certified with
        | obj inner =>
          obtain ⟨text, named, shaped⟩ := fields_there (name := "export_sha256")
            (FvapiProof.Bundle.record_shape shaped) (.head _)
          change ((project (.record _ [.path "export_sha256" "path"]) (.obj inner)).get?
            "export_sha256").bind _ = _ at there
          rw [project_get, named] at there
          cases text with
          | str text =>
            replace there : some text = some name := there
            cases there
            exact shaped
          | null | bool | int | arr | obj => exact shaped.elim
        | null | bool | int | str | arr => exact shaped.elim
      · refine (project_get _ _ members _).trans ?_
        have tag : (((Value.obj members).get? "status").bind Value.asStr?).getD "" =
          "kernel_certificate" := tag
        rw [sits'] at tag ⊢
        cases status with
        | str text =>
          cases tag
          rfl
        | null | bool | int | arr | obj => exact absurd tag (by simp [Value.asStr?])
    | null | bool | int | str | arr => exact shape.elim
  · rename_i other
    exfalso
    rw [ite_eq_right other, FvapiSpec.Wire.projectBranch] at there
    rw [FvapiSpec.Wire.BranchShape] at shape
    split at shape
    · rename_i tag
      rw [ite_eq_left tag] at there
      cases child with
      | obj members =>
        replace there := (congrArg (·.bind Value.asStr?) (none_ rfl)).symm.trans there
        cases there
      | null | bool | int | str | arr => exact shape.elim
    · rename_i other
      rw [ite_eq_right other, FvapiSpec.Wire.projectBranch] at there
      rw [FvapiSpec.Wire.BranchShape] at shape
      split at shape
      · rename_i tag
        rw [ite_eq_left tag] at there
        cases child with
        | obj members =>
          replace there := (congrArg (·.bind Value.asStr?) (none_ rfl)).symm.trans there
          cases there
        | null | bool | int | str | arr => exact shape.elim
      · exact shape.elim

/-- A miss has words, be they none. -/
theorem miss_detail {log : Log} {service : Service} {request : Request} {answer : Value}
    (route : request.route = .lookup)
    (answers : Answers log service request 404 (.json answer)) :
    ∃ detail, answer.get? "detail" = some (.str detail) := by
  obtain ⟨body, outcome⟩ := answer_outcome answers
  rw [route] at outcome
  obtain ⟨child, there, shape⟩ := outcome_member (name := "detail") outcome
    (fun one found => by cases Option.some.inj found; rfl) rfl
  cases child with
  | str detail => exact ⟨detail, there⟩
  | null | bool | int | arr | obj => exact shape.elim

end FvapiProof.Client
