import FvapiProof.Store.SnapshotPure
import FvapiProof.Store.SurfacePrivate
import FvapiSpec.Store.Formats

open private FvapiProof.Store.Model.reservationDeterministic
  from FvapiProof.Store.Model.Reservation
open private FvapiProof.Store.Model.allocationDeterministic from FvapiProof.Store.Model.Production

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.StoreModel

theorem cursorAllocationUnique {limits : Limits} {table : List Cursor} {now : Nat}
    {context : CursorContext} {position retained pinned : Nat} {entropy : List Entropy}
    {first second : Except PinError (Cursor × List Entropy)}
    (one : CursorAllocation limits table now context position retained pinned entropy first)
    (two : CursorAllocation limits table now context position retained pinned entropy second) :
    first = second := by
  cases one <;> cases two
  all_goals try rfl
  all_goals grind only [FvapiProof.Store.Model.reservationDeterministic,
    FvapiProof.Store.Model.allocationDeterministic]

theorem cursorAllocationNativeSound (limits : Fvapi.Store.Limits)
    (table : List Fvapi.Store.Cursor) (now : Nat) (context : Fvapi.Store.CursorContext)
    (position retained pinned : Nat) (entropy : List Fvapi.Store.Entropy)
    (entropyValid : EntropyValid (entropy.map toEntropy)) :
    CursorAllocation (toLimits limits) (table.map toCursor) now (toCursorContext context)
      position retained pinned (entropy.map toEntropy)
      (((Fvapi.Store.allocateCursor limits table now context position
        retained pinned entropy).mapError
        toPinError).map fun result => (toCursor result.1, result.2.map toEntropy)) := by
  have usageExact : toUsage (Fvapi.Store.cursorUsage table) =
      ⟨0, 0, 0, (table.map toCursor).length,
        ((table.map toCursor).map Cursor.retainedBytes).sum,
        ((table.map toCursor).map Cursor.pinnedBytes).sum⟩ := by
    simp only [toUsage, Fvapi.Store.cursorUsage, List.length_map, List.map_map,
      Function.comp_def, toCursor]
  have handles : (table.map toCursor).map Cursor.handle =
      table.map Fvapi.Store.Cursor.handle := by
    simp only [List.map_map, Function.comp_def, toCursor]
  by_cases invalid : ¬ context.Valid ∨ Fvapi.Store.maxNumber < position
  · have bad : ¬ (toCursorContext context).Valid ∨ maxNumber < position := by
      rcases invalid with contextBad | positionBad
      · exact Or.inl (fun valid => contextBad ((cursorContextValidExact context).mpr valid))
      · exact Or.inr positionBad
    simpa only [Fvapi.Store.allocateCursor, Fvapi.Store.allocateCursorTrace,
      ite_eq_left invalid, Except.map, Except.mapError, toPinError] using
      (CursorAllocation.invalid (limits := toLimits limits) (table := table.map toCursor)
        (now := now) (retainedBytes := retained) (pinnedBytes := pinned)
        (entropy := entropy.map toEntropy) bad)
  · have validated : context.Valid ∧ position ≤ Fvapi.Store.maxNumber := by
      simpa only [not_or, Classical.not_not, Nat.not_lt] using invalid
    have contextValid := (cursorContextValidExact context).mp validated.1
    by_cases overflow : Fvapi.Store.maxNumber < now + limits.cursorLifetime
    · simpa only [Fvapi.Store.allocateCursor, Fvapi.Store.allocateCursorTrace,
        ite_eq_right invalid, ite_eq_left overflow, Except.map, Except.mapError, toPinError] using
        (CursorAllocation.overflow (limits := toLimits limits) (table := table.map toCursor)
          (retainedBytes := retained) (pinnedBytes := pinned) (entropy := entropy.map toEntropy)
          contextValid validated.2 overflow)
    · have expires : now + limits.cursorLifetime ≤ Fvapi.Store.maxNumber := by omega
      cases reserved : Fvapi.Store.reserve limits (Fvapi.Store.cursorUsage table)
          ⟨0, 0, 0, 1, retained, pinned⟩ with
      | error resource =>
        have reservation : Reservation (toLimits limits) (toUsage (Fvapi.Store.cursorUsage table))
            (toUsage ⟨0, 0, 0, 1, retained, pinned⟩) (.error (toResource resource)) :=
          (FvapiProof.Store.Model.reservationExact limits _ _ _).mp (by
            simp only [FvapiSpec.StoreModel.reserve, reserved])
        rw [usageExact] at reservation
        simpa only [Fvapi.Store.allocateCursor, Fvapi.Store.allocateCursorTrace,
          ite_eq_right invalid, ite_eq_right overflow, reserved, Except.map, Except.mapError,
          toPinError] using CursorAllocation.busy contextValid validated.2 expires reservation
      | ok usage =>
        have reservation : Reservation (toLimits limits) (toUsage (Fvapi.Store.cursorUsage table))
            (toUsage ⟨0, 0, 0, 1, retained, pinned⟩) (.ok (toUsage usage)) :=
          (FvapiProof.Store.Model.reservationExact limits _ _ _).mp (by
            simp only [FvapiSpec.StoreModel.reserve, reserved])
        rw [usageExact] at reservation
        cases allocated : Fvapi.Store.allocate (table.map Fvapi.Store.Cursor.handle) 8 entropy with
        | mk selected remaining =>
          cases selected with
          | error error =>
            cases error with
            | entropyUnavailable =>
              have relation := (FvapiProof.Store.Model.allocationExact
                (table.map Fvapi.Store.Cursor.handle) entropy (.error .entropyUnavailable)
                (remaining.map toEntropy) entropyValid).mp (by
                  simp only [allocation, allocated, toAllocationError])
              rw [← handles] at relation
              simpa only [Fvapi.Store.allocateCursor, Fvapi.Store.allocateCursorTrace,
                ite_eq_right invalid, ite_eq_right overflow, reserved, allocated,
                Except.map, Except.mapError, toPinError] using
                CursorAllocation.entropyError contextValid validated.2 expires reservation relation
            | collisionExhausted =>
              have relation := (FvapiProof.Store.Model.allocationExact
                (table.map Fvapi.Store.Cursor.handle) entropy (.error .collisionExhausted)
                (remaining.map toEntropy) entropyValid).mp (by
                  simp only [allocation, allocated, toAllocationError])
              rw [← handles] at relation
              simpa only [Fvapi.Store.allocateCursor, Fvapi.Store.allocateCursorTrace,
                ite_eq_right invalid, ite_eq_right overflow, reserved, allocated,
                Except.map, Except.mapError, toPinError] using
                CursorAllocation.collisionError contextValid validated.2 expires
                  reservation relation
          | ok handle =>
            have relation := (FvapiProof.Store.Model.allocationExact
              (table.map Fvapi.Store.Cursor.handle) entropy (.ok handle)
              (remaining.map toEntropy) entropyValid).mp (by
                simp only [allocation, allocated])
            rw [← handles] at relation
            simpa only [Fvapi.Store.allocateCursor, Fvapi.Store.allocateCursorTrace,
              ite_eq_right invalid, ite_eq_right overflow, reserved, allocated,
              Except.map, Except.mapError, toCursor, toLimits] using
              CursorAllocation.ok contextValid validated.2 expires reservation relation

theorem cursorAllocationNativeExact (limits : Fvapi.Store.Limits)
    (table : List Fvapi.Store.Cursor) (now : Nat) (context : Fvapi.Store.CursorContext)
    (position retained pinned : Nat) (entropy : List Fvapi.Store.Entropy)
    (entropyValid : EntropyValid (entropy.map toEntropy))
    (result : Except PinError (Cursor × List Entropy)) :
    (((Fvapi.Store.allocateCursor limits table now context position
        retained pinned entropy).mapError
      toPinError).map fun value => (toCursor value.1, value.2.map toEntropy)) = result ↔
    CursorAllocation (toLimits limits) (table.map toCursor) now (toCursorContext context)
      position retained pinned (entropy.map toEntropy) result := by
  have sound := cursorAllocationNativeSound limits table now context position retained pinned
    entropy entropyValid
  constructor
  · intro same
    rw [same] at sound
    exact sound
  · exact cursorAllocationUnique sound

theorem allocationFieldsExact (base : PureSurface) :
    AllocationExactFor (FvapiSpec.Store.Formats.bindAllocation (bindModelFields base)) := by
  refine ⟨FvapiProof.Store.Model.counterFieldExact base,
    FvapiProof.Store.Model.reserveFieldExact base, ?_⟩
  intro limits table now context position retained pinned entropy result _ _ valid
  have entropyRoundTrip : (entropy.map fromEntropy).map toEntropy = entropy := by
    simp [List.map_map, Function.comp_def]
  have tableRoundTrip : (table.map fromCursor).map toCursor = table := by
    simp [List.map_map, Function.comp_def]
  have nativeValid : EntropyValid ((entropy.map fromEntropy).map toEntropy) := by
    simpa only [entropyRoundTrip] using valid
  simpa only [FvapiSpec.Store.Formats.bindAllocation, limitsSpecRoundTrip, tableRoundTrip,
    cursorContextSpecRoundTrip, entropyRoundTrip] using cursorAllocationNativeExact
      (fromLimits limits) (table.map fromCursor) now (fromCursorContext context)
      position retained pinned (entropy.map fromEntropy) nativeValid result

#print axioms allocationFieldsExact
#print axioms cursorAllocationNativeExact
#print axioms cursorAllocationUnique

end FvapiProof.Store.Snapshot
