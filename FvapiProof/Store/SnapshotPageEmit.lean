import FvapiProof.Store.SnapshotPageEmitBase

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.StoreModel

theorem emitPageSound (bridge : SnapshotBridge) (hash : Hash) (limits : Limits)
    (policy : CollectionPolicy) (pin : PinnedCollection) (table : List Cursor) (now : Nat)
    (handle : Option String) (limit budget : Nat) (size : List Fvapi.Json.Value → Bool → Nat)
    (used : Usage) (retained pinned : Nat) (entropy : List Entropy)
    (domain : pin.data = none ∨ pin.Valid hash limits policy) (tableValid : CursorTableValid table)
    (entropyValid : EntropyValid entropy) :
    EmitPage limits pin table now handle limit budget size used retained pinned entropy
      (FvapiSpec.StoreModel.emitPage bridge limits pin table now handle limit budget size used
        retained pinned entropy) := by
  have tableRoundtrip : (table.map fromCursor).map toCursor = table := by
    simp [List.map_map, Function.comp_def]
  have entropyRoundtrip : (entropy.map fromEntropy).map toEntropy = entropy := by
    simp [List.map_map, Function.comp_def]
  have mappedEntropy : EntropyValid ((entropy.map fromEntropy).map toEntropy) := by
    simpa only [entropyRoundtrip] using entropyValid
  have pageRelation := pagePinnedSound bridge pin table now handle limit budget size tableValid
  unfold FvapiSpec.StoreModel.emitPage Fvapi.Store.emitPage
  simp only [bind, pure, Except.bind, Except.pure, throwThe, MonadExceptOf.throw, throw,
    Except.mapError, Except.map]
  cases pageAt : Fvapi.Store.pagePinned (fromPinnedCollection bridge pin) (table.map fromCursor)
      now handle limit budget size with
  | error error =>
    simp only [FvapiSpec.StoreModel.pagePinned, pageAt, Except.mapError, Except.map] at pageRelation
    simpa [pageAt] using EmitPage.pageError (limits := limits) (used := used) (retainedBytes :=
      retained)
      (pinnedBytes := pinned) (entropy := entropy) pageRelation
  | ok page =>
    simp only [FvapiSpec.StoreModel.pagePinned, pageAt, Except.mapError, Except.map] at pageRelation
    have present := pinnedPageOkPresent pageRelation
    have pinValid : pin.Valid hash limits policy := by
      rcases domain with absent | valid
      · simp [absent] at present
      · exact valid
    have bounds := pinnedCollectionBounds pinValid
    cases replyAt : Fvapi.Store.reserve (fromLimits limits) (fromUsage used)
        ⟨0, 0, size page.items page.next.isSome, 0, 0, 0⟩ with
    | error resource =>
      have reservation := (FvapiProof.Store.Model.reservationExact (fromLimits limits)
        (fromUsage used) ⟨0, 0, size page.items page.next.isSome, 0, 0, 0⟩
          (.error (toResource resource))).mp (by simp [FvapiSpec.StoreModel.reserve, replyAt])
      simp only [limitsSpecRoundTrip, usageSpecRoundTrip] at reservation
      simpa [pageAt, replyAt, toPinError, replyCharge, toPage] using
        EmitPage.replyBusy (retainedBytes := retained) (pinnedBytes := pinned) (entropy := entropy)
          pageRelation reservation
    | ok usage =>
      have replyReservation := (FvapiProof.Store.Model.reservationExact (fromLimits limits)
        (fromUsage used) ⟨0, 0, size page.items page.next.isSome, 0, 0, 0⟩
          (.ok (toUsage usage))).mp (by simp [FvapiSpec.StoreModel.reserve, replyAt])
      simp only [limitsSpecRoundTrip, usageSpecRoundTrip] at replyReservation
      cases nextAt : page.next with
      | none =>
        simp only [nextAt, Option.isSome_none] at replyAt
        have next : (toPage page).next = none := nextAt
        have reservation : Reservation limits used (replyCharge (size (toPage page).items false))
            (.ok (toUsage usage)) := by simpa [replyCharge, toPage, nextAt, toUsage] using
              replyReservation
        simpa [pageAt, replyAt, nextAt, toEmittedPage, tableRoundtrip, entropyRoundtrip] using
          EmitPage.terminal (retainedBytes := retained) (pinnedBytes := pinned) (entropy := entropy)
            pageRelation next reservation
      | some position =>
        simp only [nextAt, Option.isSome_some] at replyAt
        have next : (toPage page).next = some position := nextAt
        have positionBound := pinnedContinuationBound pageRelation next bounds.2
        have nativeContext : (fromCursorContext pin.context).Valid :=
          (cursorContextValidExact _).mpr (by simpa only [cursorContextSpecRoundTrip] using
            bounds.1)
        have reservation : Reservation limits used (replyCharge (size (toPage page).items true))
            (.ok (toUsage usage)) := by simpa [replyCharge, toPage, nextAt, toUsage] using
              replyReservation
        by_cases overflow : maxNumber < now + limits.cursorLifetime
        · have nativeGuard : (fromCursorContext pin.context).Valid ∧
              position ≤ Fvapi.Store.maxNumber ∧
              Fvapi.Store.maxNumber < now + (fromLimits limits).cursorLifetime :=
            ⟨nativeContext, positionBound, overflow⟩
          simpa [pageAt, replyAt, nextAt, fromPinnedCollection, nativeGuard, toPinError] using
            EmitPage.cursorOverflow (retainedBytes := retained) (pinnedBytes := pinned)
              (entropy := entropy) pageRelation next reservation bounds.1 positionBound overflow
        · have expires : now + limits.cursorLifetime ≤ maxNumber := Nat.le_of_not_gt overflow
          have nativeGuard : ¬ ((fromCursorContext pin.context).Valid ∧
              position ≤ Fvapi.Store.maxNumber ∧
              Fvapi.Store.maxNumber < now + (fromLimits limits).cursorLifetime) := by
            rintro ⟨_, _, bad⟩
            exact overflow bad
          cases cursorReserveAt : Fvapi.Store.reserve (fromLimits limits) usage
              ⟨0, 0, 0, 1, retained, pinned⟩ with
          | error resource =>
            have cursorReservation := (FvapiProof.Store.Model.reservationExact (fromLimits limits)
              usage ⟨0, 0, 0, 1, retained, pinned⟩ (.error (toResource resource))).mp
                (by simp [FvapiSpec.StoreModel.reserve, cursorReserveAt])
            simp only [limitsSpecRoundTrip, toUsage] at cursorReservation
            simpa [pageAt, replyAt, nextAt, fromPinnedCollection, nativeGuard,
              cursorReserveAt, toPinError] using
              EmitPage.cursorBusy (entropy := entropy) pageRelation next reservation expires
                cursorReservation
          | ok cursorUsage =>
            have cursorReservation := (FvapiProof.Store.Model.reservationExact (fromLimits limits)
              usage ⟨0, 0, 0, 1, retained, pinned⟩ (.ok (toUsage cursorUsage))).mp
                (by simp [FvapiSpec.StoreModel.reserve, cursorReserveAt])
            simp only [limitsSpecRoundTrip, toUsage] at cursorReservation
            have allocatedRelation := cursorAllocationNativeSound (fromLimits limits)
              (table.map fromCursor) now (fromCursorContext pin.context) position retained pinned
              (entropy.map fromEntropy) mappedEntropy
            simp only [limitsSpecRoundTrip, tableRoundtrip, cursorContextSpecRoundTrip,
              entropyRoundtrip] at allocatedRelation
            cases allocatedAt : Fvapi.Store.allocateCursor (fromLimits limits) (table.map
              fromCursor)
                now (fromCursorContext pin.context) position retained pinned
                (entropy.map fromEntropy) with
            | error error =>
              simp only [allocatedAt, Except.map, Except.mapError] at allocatedRelation
              simpa [pageAt, replyAt, nextAt, nativeGuard, cursorReserveAt, allocatedAt,
                fromPinnedCollection] using EmitPage.cursorError pageRelation next reservation
                  cursorReservation allocatedRelation
            | ok produced =>
              obtain ⟨cursor, remaining⟩ := produced
              simp only [allocatedAt, Except.map, Except.mapError] at allocatedRelation
              have fresh := cursorAllocationFresh allocatedRelation
              have nativeFresh : cursor.handle ∉
                  (table.map fromCursor).map Fvapi.Store.Cursor.handle := by
                simpa [List.map_map, Function.comp_def, fromCursor, toCursor] using fresh
              have installed : CursorInstall table (toCursor cursor)
                  (.ok (table ++ [toCursor cursor])) := CursorInstall.fresh fresh
              have installedAt : Fvapi.Store.installCursor (table.map fromCursor) cursor =
                  .ok (table.map fromCursor ++ [cursor]) := by
                rw [Fvapi.Store.installCursor, ite_eq_right nativeFresh]
              simpa [pageAt, replyAt, nextAt, nativeGuard, cursorReserveAt, allocatedAt,
                fromPinnedCollection, installedAt, toEmittedPage, List.map_append,
                tableRoundtrip, toCursor] using
                EmitPage.continued pageRelation next reservation cursorReservation allocatedRelation
                  installed

theorem emitPageExact (bridge : SnapshotBridge) (hash : Hash) (limits : Limits)
    (policy : CollectionPolicy) (pin : PinnedCollection) (table : List Cursor) (now : Nat)
    (handle : Option String) (limit budget : Nat) (size : List Fvapi.Json.Value → Bool → Nat)
    (used : Usage) (retained pinned : Nat) (entropy : List Entropy)
    (result : Except PinError EmittedPage) (domain : pin.data = none ∨ pin.Valid hash limits policy)
    (tableValid : CursorTableValid table) (entropyValid : EntropyValid entropy) :
    FvapiSpec.StoreModel.emitPage bridge limits pin table now handle limit budget size used
      retained pinned entropy = result ↔
      EmitPage limits pin table now handle limit budget size used retained pinned entropy result
        := by
  have actual := emitPageSound bridge hash limits policy pin table now handle limit budget size used
    retained pinned entropy domain tableValid entropyValid
  constructor
  · intro same
    exact same ▸ actual
  · exact emitPageUnique tableValid actual

theorem emitPageFieldExact (bridge : SnapshotBridge) (base : PureSurface) :
    ∀ hash limits policy pin table now handle limit budget size used retained pinned entropy result,
      (pin.data = none ∨ pin.Valid hash limits policy) → CursorTableValid table → limits.Valid →
        EntropyValid entropy →
      ((bindSnapshotFields bridge base).emitPage limits pin table now handle limit budget size used
        retained pinned entropy = result ↔
        EmitPage limits pin table now handle limit budget size used retained pinned entropy
          result) := by
  intro hash limits policy pin table now handle limit budget size used retained pinned entropy
    result
    domain valid limitsValid entropyValid
  exact emitPageExact bridge hash limits policy pin table now handle limit budget size used retained
    pinned entropy result domain valid entropyValid

end FvapiProof.Store.Snapshot
