import Fvapi.Client.Report
import FvapiProof.Bundle.Manifest
import FvapiProof.DigestAnswer
import FvapiSelf.Client

/-! What a run ends with: its exit code, the record of a judgement (contract U9 F). -/
namespace FvapiProof.Client

open Fvapi.Client FvapiSpec.Client
open Fvapi.Json (Value)

theorem exit_same (told : Told) : told.exit = FvapiSpec.Client.exit told := by
  have pass : ∀ judged : Judged, (if judged.passed = true then (0 : UInt32) else 1) =
      if judged.causes = [] then 0 else 1 := by
    intro judged
    rw [Judged.passed]
    cases judged.causes <;> rfl
  cases told with
  | unstated cause why =>
    cases cause with
    | digest cause => exact FvapiProof.DigestAnswer.exit_table cause
    | moduleFile | incompleteEnvironment => rfl
  | found answer entry path judged =>
    cases judged with
    | none => rfl
    | some judged => exact pass judged
  | verdict judged => exact pass judged
  | usage | taken | refused | unreachable | badResponse | unsupported | missed | fetched => rfl

/-! ## The record of a judgement -/

theorem present_cons (name : String) (value : Option Value) (rest : List (String × Option Value)) :
    present ((name, value) :: rest) = Report.optional name value ++ present rest := by
  cases value <;> rfl

theorem present_nil : present [] = [] := rfl

theorem kernel_same (one : Kernel) : Report.kernel one = FvapiSpec.Client.kernel one := by
  obtain ⟨kernel, status⟩ := one
  cases kernel <;> cases status <;> rfl

theorem accepted_same (judged : Judged) :
    Report.acceptedBy judged = FvapiSpec.Client.accepted judged.kernels := by
  rw [Report.acceptedBy, Fvapi.Verify.accepting, FvapiSpec.Client.accepted]
  have same : ∀ (run : Kernel) (kernel : Fvapi.Verify.KernelId),
      (run.kernel == kernel && Fvapi.Verify.accepted run) =
        Decidable.decide (run.kernel = kernel ∧ run.status = .accept) := by
    intro run kernel
    rw [Bool.eq_iff_iff]
    simp [Fvapi.Verify.accepted]
  simp only [same]

theorem said_same (one : Said) : Report.said one = FvapiSpec.Client.manifest one := by
  rw [Report.said, FvapiSpec.Client.manifest]
  simp only [present_cons, present_nil, List.append_nil]
  rfl

theorem receipt_same (build : String) (judged : Judged) :
    Report.receipt build judged = FvapiSpec.Client.receipt build judged := by
  obtain ⟨causes, diagnostics, said, statement, modules, name, permitted, whole, borrowed,
    challenge, kernels, profile, atMs⟩ := judged
  rw [Report.receipt, FvapiSpec.Client.receipt, Judged.passed]
  cases causes with
  | cons => rfl
  | nil =>
    rcases whole with _ | ⟨sha256, bytes⟩
    · rfl
    · cases challenge with
      | none => rfl
      | some challenge =>
        rcases profile with _ | ⟨profile, comparator⟩
        · rfl
        · dsimp only [List.isEmpty_nil]
          simp only [present_cons, present_nil, funext kernel_same, funext said_same,
            List.append_assoc, List.append_nil]
          rfl

theorem judged_recorded (build : String) (judged : Judged) :
    Recorded build (Report.judgedValue build judged) judged := by
  rw [Recorded, Report.judgedValue, record]
  have verdict_ : (if judged.passed = true then "pass" else "fail") =
      if judged.causes = [] then "pass" else "fail" := by
    rw [Judged.passed]
    cases judged.causes <;> rfl
  have kernels_ : (if judged.kernels.isEmpty = true then [] else
      [("kernels", Value.arr (judged.kernels.map Report.kernel)),
        ("accepted_by", Report.texts (Report.acceptedBy judged))]) =
      Report.optional "kernels" (if judged.kernels = [] then none
        else some (.arr (judged.kernels.map FvapiSpec.Client.kernel))) ++
      Report.optional "accepted_by" (if judged.kernels = [] then none
        else some (texts (accepted judged.kernels))) := by
    rw [accepted_same, funext kernel_same]
    cases judged.kernels <;> rfl
  rw [verdict_, kernels_, receipt_same, funext said_same]
  simp only [present_cons, present_nil, List.append_assoc, List.append_nil]
  rfl

theorem optional_other {name other : String} (value : Option Value) (no : other ≠ name) :
    (Report.optional other value).find? (·.1 == name) = none := by
  cases value with
  | none => rfl
  | some value => simp [Report.optional, no]

/-- What stands behind a hit = its own judgement, no word of the service or the entry. -/
theorem found_verification (build : String) (answer entry : Value) (path : String)
    (judged : Option Judged) : (Report.value build (.found answer entry path judged)).get?
      "verification" = judged.map (Report.judgedValue build) := by
  rw [Report.value, FvapiProof.Bundle.get_object, List.find?_append, List.find?_append,
    List.find?_append]
  have first : ((Report.members answer).filter (·.1 ∉ Report.added)).find? (·.1 == "verification") =
      none := by
    refine List.find?_eq_none.mpr fun one inside same => ?_
    have out := (List.mem_filter.mp inside).2
    rw [beq_iff_eq.mp same] at out
    exact absurd out (by decide)
  have words : (Report.words entry).find? (·.1 == "verification") = none := by
    simp only [Report.words, List.flatMap_cons, List.flatMap_nil, List.find?_append]
    simp [optional_other]
  rw [first, words]
  cases judged <;> rfl

theorem ends : FvapiSelf.Client.Ends := by
  intro build told
  refine ⟨exit_same told, ?_⟩
  cases told with
  | verdict judged => exact judged_recorded build judged
  | found answer entry path judged =>
    cases judged with
    | none => exact found_verification build answer entry path none
    | some judged =>
      exact ⟨_, found_verification build answer entry path (some judged),
        judged_recorded build judged⟩
  | _ => trivial

end FvapiProof.Client
