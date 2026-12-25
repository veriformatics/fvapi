import FvapiProof.Store.Model.StructureBridge
import Fvapi.Store.Views
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

theorem openMissUniqueRows (before after : State) (same : before.revisions = after.revisions) :
    OpenMissUnique before ↔ OpenMissUnique after := by
  simp only [OpenMissUnique, currentRows, latestRow, same]

theorem openMissUniqueOfHistory (state : State) (history : OpenMissHistoryUnique state) :
    OpenMissUnique state := by
  have full := history state.revisions.length (Nat.le_refl _)
  simpa only [List.take_length] using full

theorem stateOpenMissHistory (state : State) (valid : state.Valid) :
    OpenMissHistoryUnique state := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, history, _⟩ := valid
  exact history

theorem stateOpenMissUnique (state : State) (valid : state.Valid) : OpenMissUnique state :=
  openMissUniqueOfHistory state (stateOpenMissHistory state valid)

theorem openMissHistoryRows (before after : State) (same : before.revisions = after.revisions) :
    OpenMissHistoryUnique before ↔ OpenMissHistoryUnique after := by
  constructor
  · intro history n bound
    have part := history n (by simpa only [same] using bound)
    exact (openMissUniqueRows _ _ (congrArg (List.take n) same)).mp part
  · intro history n bound
    have part := history n (by simpa only [same] using bound)
    exact (openMissUniqueRows _ _ (congrArg (List.take n) same)).mpr part

theorem openMissHistoryAppendOne (before after : State) (row : Row)
    (same : after.revisions = before.revisions ++ [row])
    (history : OpenMissHistoryUnique before) (final : OpenMissUnique after) :
    OpenMissHistoryUnique after := by
  intro count bound
  by_cases old : count ≤ before.revisions.length
  · have sameTake : after.revisions.take count = before.revisions.take count := by
      rw [same, List.take_append_of_le_length old]
    exact (openMissUniqueRows _ _ sameTake).mpr (history count old)
  · have length : after.revisions.length = before.revisions.length + 1 := by
      simp only [same, List.length_append, List.length_singleton]
    have full : count = after.revisions.length := by omega
    subst count
    exact (openMissUniqueRows _ _ (List.take_length ..)).mpr final

theorem successRows {before after : State} {facts : Facts} {ids : Selection}
    {command : Command} {result : Result}
    (success : Success before facts ids command after result) :
    after.revisions = before.revisions ∨
      ∃ row, after.revisions = before.revisions ++ [row] := by
  cases success
  all_goals first
    | solve
      | apply Or.inl; simp [extend]
      | exact Or.inr ⟨_, rfl⟩
    | skip
  case admit request rows joined =>
    rcases joined with ⟨_, rfl⟩ | ⟨id, revision, old, _, _, rfl⟩
    · exact Or.inl (by simp [extend])
    · exact Or.inr ⟨_, rfl⟩

theorem applyHistoryUniqueOfFinal {policy : OwnerPolicy} {before after : State}
    {command : Command} {facts : Facts} {result : Except Error Result}
    (history : OpenMissHistoryUnique before)
    (relation : Apply policy before command facts after result) (final : OpenMissUnique after) :
    OpenMissHistoryUnique after := by
  cases relation with
  | rejected => exact history
  | accepted _ _ success =>
    rcases successRows success with same | ⟨row, same⟩
    · exact (openMissHistoryRows _ _ same).mpr history
    · exact openMissHistoryAppendOne before after row same history final

theorem openMissHistoryEmpty (state : State) (empty : state.revisions = []) :
    OpenMissHistoryUnique state := by
  simp [OpenMissHistoryUnique, OpenMissUnique, currentRows, latestRow, empty]

private theorem rowOpenFrom (row : Row) : (fromRow row).Open ↔ row.Open := by
  cases value : row.state <;>
    simp [Fvapi.Store.Row.Open, Row.Open, fromRow, fromRowState, value]

private theorem rowMissFrom (row : Row) :
    (fromRow row).origin.kind = .miss ↔ row.origin.kind = .miss := by
  change fromOriginKind row.origin.kind = fromOriginKind OriginKind.miss ↔ _
  exact fromOriginKindEq _ _

private theorem rowKeysFrom (left right : Row) :
    (fromRow left).origin.keys = (fromRow right).origin.keys ↔
      left.origin.keys = right.origin.keys := by
  constructor
  · intro equal
    change fromKeys left.origin.keys = fromKeys right.origin.keys at equal
    simpa only [keysSpecRoundTrip] using congrArg toKeys equal
  · exact congrArg fromKeys

theorem openMissUniqueFrom (state : State) :
    Fvapi.Store.OpenMissUnique (fromState state) ↔ OpenMissUnique state := by
  constructor
  · intro unique a b left right aMiss bMiss aOpen bOpen caller keys
    apply unique (fromRow a) (fromRow b)
    · rw [currentRowsFrom]
      exact List.mem_map.mpr ⟨a, left, rfl⟩
    · rw [currentRowsFrom]
      exact List.mem_map.mpr ⟨b, right, rfl⟩
    · exact (rowMissFrom a).mpr aMiss
    · exact (rowMissFrom b).mpr bMiss
    · exact (rowOpenFrom a).mpr aOpen
    · exact (rowOpenFrom b).mpr bOpen
    · exact caller
    · exact (rowKeysFrom a b).mpr keys
  · intro unique a b left right aMiss bMiss aOpen bOpen caller keys
    rw [currentRowsFrom] at left right
    rcases List.mem_map.mp left with ⟨a, aMember, rfl⟩
    rcases List.mem_map.mp right with ⟨b, bMember, rfl⟩
    exact unique a b aMember bMember ((rowMissFrom a).mp aMiss) ((rowMissFrom b).mp bMiss)
      ((rowOpenFrom a).mp aOpen) ((rowOpenFrom b).mp bOpen) caller ((rowKeysFrom a b).mp keys)

theorem stateTakeFrom (state : State) (count : Nat) :
    fromState { state with revisions := state.revisions.take count } =
      { fromState state with revisions := (fromState state).revisions.keepPrefix count } := by
  simp [fromState, List.map_take]

theorem openMissHistoryFrom (state : State) :
    Fvapi.Store.OpenMissHistoryUnique (fromState state) ↔ OpenMissHistoryUnique state := by
  constructor
  · intro history count bound
    have nativeBound : count ≤ (fromState state).revisions.length := by
      simpa only [fromState, FvapiProof.Store.Hist.length_ofList, List.length_map] using bound
    have part := history count nativeBound
    rw [← stateTakeFrom] at part
    exact (openMissUniqueFrom _).mp part
  · intro history count bound
    have reviewedBound : count ≤ state.revisions.length := by
      simpa only [fromState, FvapiProof.Store.Hist.length_ofList, List.length_map] using bound
    have part := (openMissUniqueFrom _).mpr (history count reviewedBound)
    simpa only [stateTakeFrom] using part

end FvapiProof.Store.Model
