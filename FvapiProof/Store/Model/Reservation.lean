import FvapiSpec.StoreModel

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

private theorem reserveSound (limits : Fvapi.Store.Limits) (used add : Fvapi.Store.Usage) :
    Reservation (toLimits limits) (toUsage used) (toUsage add) (reserve limits used add) := by
  by_cases commands : limits.queueCommands < used.commands + add.commands
  · have result : reserve limits used add = .error .commands := by
      simp only [reserve, Fvapi.Store.reserve, ite_eq_left commands, toResource]
    rw [result]
    apply Reservation.busy (r := .commands)
    · exact commands
    · intro other exhausted
      cases other <;> simp only [resourceOrder]
      all_goals first
        | decide
        | (simp only [Exhausted, toLimits, toUsage] at exhausted; omega)
  ·
    by_cases retainedBytes : limits.queueRetainedBytes < used.retainedBytes + add.retainedBytes
    · have result : reserve limits used add = .error .retainedBytes := by
        simp only [reserve, Fvapi.Store.reserve, ite_eq_right commands, ite_eq_left
          retainedBytes, toResource]
      rw [result]
      apply Reservation.busy (r := .retainedBytes)
      · exact retainedBytes
      · intro other exhausted
        cases other <;> simp only [resourceOrder]
        all_goals first
          | decide
          | (simp only [Exhausted, toLimits, toUsage] at exhausted; omega)
    ·
      by_cases replyBytes : limits.queueReplyBytes < used.replyBytes + add.replyBytes
      · have result : reserve limits used add = .error .replyBytes := by
          simp only [reserve, Fvapi.Store.reserve, ite_eq_right commands, ite_eq_right
            retainedBytes, ite_eq_left replyBytes, toResource]
        rw [result]
        apply Reservation.busy (r := .replyBytes)
        · exact replyBytes
        · intro other exhausted
          cases other <;> simp only [resourceOrder]
          all_goals first
            | decide
            | (simp only [Exhausted, toLimits, toUsage] at exhausted; omega)
      ·
        by_cases cursorHandles : limits.cursorHandles < used.cursorCount + add.cursorCount
        · have result : reserve limits used add = .error .cursorHandles := by
            simp only [reserve, Fvapi.Store.reserve, ite_eq_right commands, ite_eq_right
              retainedBytes, ite_eq_right replyBytes, ite_eq_left cursorHandles, toResource]
          rw [result]
          apply Reservation.busy (r := .cursorHandles)
          · exact cursorHandles
          · intro other exhausted
            cases other <;> simp only [resourceOrder]
            all_goals first
              | decide
              | (simp only [Exhausted, toLimits, toUsage] at exhausted; omega)
        ·
          by_cases cursorBytes : limits.cursorBytes < used.cursorBytes + add.cursorBytes
          · have result : reserve limits used add = .error .cursorBytes := by
              simp only [reserve, Fvapi.Store.reserve, ite_eq_right commands, ite_eq_right
                retainedBytes, ite_eq_right replyBytes, ite_eq_right cursorHandles, ite_eq_left
                cursorBytes, toResource]
            rw [result]
            apply Reservation.busy (r := .cursorBytes)
            · exact cursorBytes
            · intro other exhausted
              cases other <;> simp only [resourceOrder]
              all_goals first
                | decide
                | (simp only [Exhausted, toLimits, toUsage] at exhausted; omega)
          ·
            by_cases pinnedBytes : limits.pinnedBytes < used.pinnedBytes + add.pinnedBytes
            · have result : reserve limits used add = .error .pinnedBytes := by
                simp only [reserve, Fvapi.Store.reserve, ite_eq_right commands, ite_eq_right
                  retainedBytes, ite_eq_right replyBytes, ite_eq_right cursorHandles,
                  ite_eq_right cursorBytes, ite_eq_left pinnedBytes, toResource]
              rw [result]
              apply Reservation.busy (r := .pinnedBytes)
              · exact pinnedBytes
              · intro other exhausted
                cases other <;> simp only [resourceOrder]
                all_goals first
                  | decide
                  | (simp only [Exhausted, toLimits, toUsage] at exhausted; omega)
            · unfold reserve
              simp only [Fvapi.Store.reserve, ite_eq_right commands, ite_eq_right retainedBytes,
                ite_eq_right replyBytes, ite_eq_right cursorHandles, ite_eq_right cursorBytes,
                ite_eq_right pinnedBytes]
              apply Reservation.accepted
              exact ⟨Nat.le_of_not_gt commands, Nat.le_of_not_gt retainedBytes, Nat.le_of_not_gt
                replyBytes, Nat.le_of_not_gt cursorHandles, Nat.le_of_not_gt cursorBytes,
                Nat.le_of_not_gt pinnedBytes⟩

private theorem exhaustionContradictsFit {limits : Limits} {used add : Usage}
    (fits : UsageFits limits used add) {resource : Resource}
    (exhausted : Exhausted limits used add resource) : False := by
  rcases fits with ⟨commands, retained, reply, handles, cursor, pinned⟩
  cases resource <;> simp only [Exhausted] at exhausted <;> omega

private theorem resourceOrderInjective {first second : Resource}
    (equal : resourceOrder first = resourceOrder second) : first = second := by
  cases first <;> cases second <;> simp only [resourceOrder] at equal <;> first | rfl | omega

private theorem reservationDeterministic {limits : Limits} {used add : Usage}
    {first second : Except Resource Usage}
    (one : Reservation limits used add first) (two : Reservation limits used add second) :
    first = second := by
  cases one with
  | accepted fits =>
    cases two with
    | accepted _ => rfl
    | busy exhausted _ => exact False.elim (exhaustionContradictsFit fits exhausted)
  | busy exhausted least =>
    cases two with
    | accepted fits => exact False.elim (exhaustionContradictsFit fits exhausted)
    | busy otherExhausted otherLeast =>
      have equal := resourceOrderInjective
        (Nat.le_antisymm (least _ otherExhausted) (otherLeast _ exhausted))
      cases equal
      rfl

theorem reservationExact :
  ∀ limits used add result, FvapiSpec.StoreModel.reserve limits used add = result ↔
      FvapiSpec.Store.Reservation (FvapiSpec.StoreModel.toLimits limits)
        (FvapiSpec.StoreModel.toUsage used) (FvapiSpec.StoreModel.toUsage add) result := by
  intro limits used add result
  constructor
  · intro equality
    rw [← equality]
    exact reserveSound limits used add
  · intro relation
    exact reservationDeterministic (reserveSound limits used add) relation

end FvapiProof.Store.Model
