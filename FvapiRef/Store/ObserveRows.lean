import Fvapi.Store.ObserveRows

namespace Fvapi.Store.ObserveRows

open Fvapi.Json Fvapi.Store.ObservePages

/-- A directory bucket's `directory_pending_bindings` rows `[a, b)` (`pendingBindingsPart`). -/
def pendingBindingsPartR (d : Nat) (bucket : List (ModelTables.DirSlot × Nat)) (_ a b : Nat) :
    List Row :=
  ObserveWindow.flatL (histIndexed (pendingHist bucket)) (fun _ v => nameCount v)
    (versionBindingsPartR d) a (b - a)

/-- The first `n` rows' widths, summed (no list built). -/
def widthSum : Nat → List Row → Nat
  | 0, _ => 0
  | _, [] => 0
  | n + 1, r :: rs => r.width + widthSum n rs

end Fvapi.Store.ObserveRows
