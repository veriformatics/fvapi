import FvapiProof.Store.ServeRead

/-! What the engine looks at before it takes a command on (contract `docs/contracts/U4B-native.md`
§ 4, N3): its form, + the audit that it owes, by the reviewed text. -/
open private Fvapi.Store.DevCommand.scalarShape Fvapi.Store.DevCommand.record
  from Fvapi.Store.DevCommand

namespace FvapiProof.Store.ServeForm

open Fvapi.Json (Value)
open FvapiSpec.StoreServe FvapiSpec.StoreModel FvapiSpec.Store.Formats
open Fvapi.Store.DevCommand (transportShape transportFields transportBranches answerAudit)
open FvapiProof.Store.Formats (member_equal text_equal number_equal field_equal audit_value_exact
  encode_record_exact)
open FvapiProof.Store.ServeRead (actor_same record_same)

theorem scalar_shaped (kind : Fvapi.Store.Scalar) (value : Value) :
    Fvapi.Store.DevCommand.scalarShape kind value = true ↔
      ScalarShaped (Convert.scalar kind) value := by
  cases kind <;> cases value <;>
    simp [Fvapi.Store.DevCommand.scalarShape, Convert.scalar, ScalarShaped, Value.asInt?,
      Value.asStr?, Value.asBool?]

theorem field_names : ∀ fields : List Fvapi.Store.Field,
    (Convert.fieldsOf fields).map Prod.fst = fields.map Prod.fst
  | [] => rfl
  | (name, _, _) :: fields => congrArg (name :: ·) (field_names fields)

mutual
theorem shaped (schema : Fvapi.Store.Schema) (value : Value) :
    transportShape schema value = true ↔ Shaped (Convert.schema schema) value := by
  cases schema with
  | scalar kind => exact scalar_shaped kind value
  | array low high item =>
    cases value with
    | arr values =>
      simp only [transportShape, Convert.schema, Shaped, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, and_assoc]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun value => imp_congr_right fun _ => shaped item value
    | _ => simp only [transportShape, Convert.schema, Shaped, Bool.false_eq_true]
  | record fields =>
    cases value with
    | obj members =>
      simp only [transportShape, Convert.schema, Shaped, Bool.and_eq_true, List.all_eq_true,
        field_names]
      refine and_congr (forall_congr' fun given => imp_congr_right fun _ => ?_)
        (fields_shaped fields _)
      simp only [List.any_eq_true, beq_iff_eq, List.mem_map]
      exact exists_congr fun field => and_congr_right fun _ => eq_comm
    | _ => simp only [transportShape, Convert.schema, Shaped, Bool.false_eq_true]
  | union branches => exact branches_shaped branches value
  | object => cases value <;> simp only [transportShape, Convert.schema, Shaped, Bool.false_eq_true]

theorem fields_shaped (fields : List Fvapi.Store.Field) (value : Value) :
    transportFields fields value = true ↔ FieldsShaped (Convert.fieldsOf fields) value := by
  cases fields with
  | nil => simp only [transportFields, Convert.fieldsOf, FieldsShaped]
  | cons field rest =>
    obtain ⟨name, needed, item⟩ := field
    simp only [transportFields, Convert.fieldsOf, FieldsShaped, Bool.and_eq_true, member_equal]
    refine and_congr ?_ (fields_shaped rest value)
    cases Fvapi.Store.member value name with
    | none => simp only [Bool.not_eq_true']
    | some child => exact shaped item child

theorem branches_shaped (branches : List Fvapi.Store.Schema) (value : Value) :
    transportBranches branches value = true ↔ BranchShaped (Convert.branchesOf branches) value := by
  cases branches with
  | nil => simp only [transportBranches, Convert.branchesOf, BranchShaped, Bool.false_eq_true]
  | cons item rest =>
    simp only [transportBranches, Convert.branchesOf, BranchShaped, Bool.or_eq_true]
    exact or_congr (shaped item value) (branches_shaped rest value)
end

/-- The audit that a hit or a check owes. -/
theorem audit_owed (command : Value) : owedAudit command = (answerAudit command).map toBytes := by
  have bytes : ∀ route outcome,
      FvapiSpec.Json.canonical (FvapiSpec.Store.makeEnvelope .requestRecord
        (FvapiSpec.Store.auditValue
        (recordAt .requestContent (FvapiSpec.Store.field (FvapiSpec.Store.field command "context")
          "content"))
        ⟨0, ⟨actorAt (FvapiSpec.Store.field (FvapiSpec.Store.field command "context") "actor"),
          FvapiSpec.Store.numberAt (FvapiSpec.Store.field command "context") "received_ms", .null⟩,
            route, 200, outcome⟩)) =
      toBytes (Fvapi.Store.encodeRecord .requestRecord (Fvapi.Store.auditValue
        (Fvapi.Store.DevCommand.record .requestContent
          (Fvapi.Store.field (Fvapi.Store.field command "context") "content"))
        ⟨0, ⟨Fvapi.Store.DevCommand.actor (Fvapi.Store.field (Fvapi.Store.field command "context")
          "actor"), Fvapi.Store.numberAt (Fvapi.Store.field command "context") "received_ms",
            .null⟩, route, 200, outcome⟩)) := by
    intro route outcome
    rw [encode_record_exact, ← audit_value_exact, ← record_same]
    simp only [field_equal, number_equal, actor_same]
    rfl
  unfold owedAudit answerAudit
  dsimp only
  rw [text_equal command "type"]
  generalize Fvapi.Store.textAt command "type" = tag
  split
  · exact congrArg some (bytes _ _)
  · refine (congrArg some (bytes _ _)).trans ?_
    simp only [text_equal, field_equal, ← beq_iff_eq (b := "failed")]
    rfl
  · next hit check =>
    split
    · exact absurd rfl hit
    · exact absurd rfl check
    · rfl

end FvapiProof.Store.ServeForm
