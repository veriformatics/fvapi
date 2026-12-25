import Fvapi.Store.Commands
import FvapiSpec.Store.Commands

namespace StoreIssueEntry

open Fvapi.Json

theorem production_issue_binding {state : Fvapi.Store.State} {caller : String} {receipt : Value}
    (bound : Fvapi.Store.callerBindings state (.issue caller receipt)) :
    ∃ entry ∈ state.entries, Fvapi.Store.field receipt "entry" = .obj [
      ("id", .str entry.identity.id), ("revision", .int entry.identity.revision)] := bound

theorem reviewed_issue_binding {state : FvapiSpec.Store.State} {caller : String} {receipt : Value}
    (bound : FvapiSpec.Store.callerBindings state (.issue caller receipt)) :
    ∃ entry ∈ state.entries, FvapiSpec.Store.field receipt "entry" = .obj [
      ("id", .str entry.identity.id), ("revision", .int entry.identity.revision)] := bound

theorem production_empty_refused (state : Fvapi.Store.State) (caller : String) (receipt : Value)
    (empty : state.entries.newest = []) :
    ¬ Fvapi.Store.callerBindings state (.issue caller receipt) := by
  rintro ⟨entry, held, _⟩
  rw [show (entry ∈ state.entries) = (entry ∈ state.entries.newest) from rfl, empty] at held
  cases held

theorem reviewed_empty_refused (state : FvapiSpec.Store.State) (caller : String) (receipt : Value)
    (empty : state.entries = []) :
    ¬ FvapiSpec.Store.callerBindings state (.issue caller receipt) := by
  simp [FvapiSpec.Store.callerBindings, FvapiSpec.Store.IssueEntryRetained, empty]

#print axioms production_issue_binding
#print axioms reviewed_issue_binding
#print axioms production_empty_refused
#print axioms reviewed_empty_refused

end StoreIssueEntry
