import Fvapi.Client.Report
import FvapiProof.Bundle.Manifest
import FvapiProof.Client.Telling
import FvapiProof.DigestAnswer
import FvapiSelf.Client

/-! What a run ends with: its exit code, the record of a judgement (contract U9 F). -/
namespace FvapiProof.Client

open Fvapi.Client FvapiSpec.Client
open Fvapi.Json (Value)

theorem text_iff {value : Value} {name text : String} (some_ : text ≠ "") :
    textAt value name = text ↔ value.get? name = some (.str text) := by
  constructor
  · exact fun same => text_says same some_
  · intro there
    rw [textAt, there]
    rfl

theorem nested_iff {value : Value} {outer name text : String} (some_ : text ≠ "") :
    textAt ((value.get? outer).getD .null) name = text ↔
      (value.get? outer).bind (·.get? name) = some (.str text) := by
  rw [text_iff some_]
  cases value.get? outer <;> rfl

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
  | checked one =>
    rw [Told.exit, Checked.exit, FvapiSpec.Client.exit]
    simp only [ne_eq, nested_iff (show "failed" ≠ "" by decide),
      text_iff (show "full" ≠ "" by decide), text_iff (show "accept" ≠ "" by decide)]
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

/-! ## The record of a checker's answer -/

theorem answerReceipt_same (build : String) (one : Rechecked) :
    Report.answerReceipt build one = FvapiSpec.Client.answerReceipt build one := by
  obtain ⟨⟨causes, diagnostics, said, statement, modules, name, permitted, whole, borrowed,
    challenge, kernels, profile, atMs⟩, checker, input, verdict, output⟩ := one
  rw [Report.answerReceipt, FvapiSpec.Client.answerReceipt, Judged.passed]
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
        · rcases checker with _ | ⟨checker, source⟩
          · rfl
          · dsimp only [List.isEmpty_nil]
            simp only [present_cons, present_nil, funext kernel_same, funext said_same,
              List.append_nil]
            rfl

theorem rechecked_same (build : String) (one : Rechecked) :
    Report.recheckedValue build one = rechecked build one := by
  rw [Report.recheckedValue, rechecked]
  have verdict_ : (if one.judged.passed = true then "pass" else "fail") =
      if one.judged.causes = [] then "pass" else "fail" := by
    rw [Judged.passed]
    cases one.judged.causes <;> rfl
  have axioms_ : (if one.judged.passed = true then
      [("axioms", Value.object [("permitted", Report.texts one.judged.permitted)])] else []) =
      Report.optional "axioms" (if one.judged.causes = [] then
        some (.object [("permitted", texts one.judged.permitted)]) else none) := by
    rw [Judged.passed]
    cases one.judged.causes <;> rfl
  have kernels_ : (if one.judged.kernels.isEmpty = true then [] else
      [("kernels", Value.arr (one.judged.kernels.map Report.kernel)),
        ("accepted_by", Report.texts (Report.acceptedBy one.judged))]) =
      Report.optional "kernels" (if one.judged.kernels = [] then none
        else some (.arr (one.judged.kernels.map FvapiSpec.Client.kernel))) ++
      Report.optional "accepted_by" (if one.judged.kernels = [] then none
        else some (texts (accepted one.judged.kernels))) := by
    rw [accepted_same, funext kernel_same]
    cases one.judged.kernels <;> rfl
  rw [verdict_, axioms_, kernels_, answerReceipt_same]
  simp only [present_cons, present_nil, List.append_assoc, List.append_nil]
  rfl

theorem known_same (one : Checked) : Report.verification one = known one := rfl

theorem members_find (value : Value) (name : String) :
    ((Report.members value).find? (·.1 == name)).map (·.2) = value.get? name := by
  cases value <;> rfl

theorem filter_find {out : List String} {name : String} (other : name ∉ out) :
    ∀ members : List (String × Value),
      (members.filter (·.1 ∉ out)).find? (·.1 == name) = members.find? (·.1 == name)
  | [] => rfl
  | one :: rest => by
    rw [List.filter_cons]
    split
    · rw [List.find?_cons, List.find?_cons, filter_find other rest]
    · rename_i gone
      rw [filter_find other rest, List.find?_cons_of_neg]
      intro same
      rw [beq_iff_eq.mp same] at gone
      exact gone (decide_eq_true other)

theorem filter_none {out : List String} {name : String} (member : name ∈ out)
    (members : List (String × Value)) :
    (members.filter (·.1 ∉ out)).find? (·.1 == name) = none := by
  refine List.find?_eq_none.mpr fun one inside same => ?_
  have apart := (List.mem_filter.mp inside).2
  rw [beq_iff_eq.mp same] at apart
  exact of_decide_eq_true apart member

theorem optional_own (name : String) (value : Option Value) :
    ((Report.optional name value).find? (·.1 == name)).map (·.2) = value := by
  cases value with
  | none => rfl
  | some value => simp [Report.optional]

theorem placed_same (one : Checked) :
    Report.bundleOf one = placed one.answer one.path := by
  rw [placed.eq_def, Report.bundleOf]
  cases one.path with
  | none =>
    cases one.answer.get? "bundle" with
    | none => rfl
    | some own => cases own <;> rfl
  | some path =>
    dsimp only
    rw [Report.placed.eq_def]
    cases one.answer.get? "bundle" with
    | none => rfl
    | some own => cases own <;> rfl

theorem checked_records (build : String) (one : Checked) :
    Records build (Report.value build (.checked one)) (.checked one) := by
  refine ⟨?_, ?_, ?_, fun name other => ?_⟩ <;>
    rw [Report.value, Report.checkedValue, FvapiProof.Bundle.get_object, List.find?_append,
      List.find?_append, List.find?_append]
  · rw [filter_none (by simp), optional_other _ (show "recheck" ≠ "bundle" by decide), placed_same]
    simpa using optional_own "bundle" (placed one.answer one.path)
  · rw [filter_none (by simp), optional_other _ (by decide), known_same]
    simp
  · rw [filter_none (by simp), optional_other _ (by decide), funext (rechecked_same build)]
    simpa using optional_own "recheck" (one.recheck.map (rechecked build))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    rw [filter_find (by simp [other]), optional_other _ (Ne.symm other.1),
      optional_other _ (Ne.symm other.2.2)]
    simpa [Ne.symm other.2.1] using members_find one.answer name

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
  | checked one => exact checked_records build one
  | _ => trivial

end FvapiProof.Client
