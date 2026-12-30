import Fvapi.Store.Commands
import FvapiSpec.Store.Commands
import FvapiRef.Store.Commands

namespace StoreIssueEntry

open Fvapi.Json

theorem production_issue_binding {state : Fvapi.Store.State} {caller : String} {receipt : Value}
    (bound : Fvapi.Store.callerBindings state (.issue caller receipt)) :
    ∃ entry ∈ state.entries, Fvapi.Store.field receipt "entry" = .obj [
      ("id", .str entry.identity.id), ("revision", .int entry.identity.revision)] := bound.1

theorem reviewed_issue_binding {state : FvapiSpec.Store.State} {caller : String} {receipt : Value}
    (bound : FvapiSpec.Store.callerBindings state (.issue caller receipt)) :
    ∃ entry ∈ state.entries, FvapiSpec.Store.field receipt "entry" = .obj [
      ("id", .str entry.identity.id), ("revision", .int entry.identity.revision)] := bound.1

/-- E-A87: outside a check, a receipt that offers a certificate names the answer it belongs to. -/
theorem production_issue_named {state : Fvapi.Store.State} {caller : String} {receipt : Value}
    (bound : Fvapi.Store.callerBindings state (.issue caller receipt))
    (two : (Fvapi.Store.arrayAt receipt "offered").length = 2) :
    Fvapi.Store.present receipt "answer" := bound.2 two

theorem reviewed_issue_named {state : FvapiSpec.Store.State} {caller : String} {receipt : Value}
    (bound : FvapiSpec.Store.callerBindings state (.issue caller receipt))
    (two : (FvapiSpec.Store.arrayAt receipt "offered").length = 2) :
    FvapiSpec.Store.present receipt "answer" := bound.2 two

theorem production_empty_refused (state : Fvapi.Store.State) (caller : String) (receipt : Value)
    (empty : state.entries.newest = []) :
    ¬ Fvapi.Store.callerBindings state (.issue caller receipt) := by
  rintro ⟨⟨entry, held, _⟩, _⟩
  rw [show (entry ∈ state.entries) = (entry ∈ state.entries.newest) from rfl, empty] at held
  cases held

theorem reviewed_empty_refused (state : FvapiSpec.Store.State) (caller : String) (receipt : Value)
    (empty : state.entries = []) :
    ¬ FvapiSpec.Store.callerBindings state (.issue caller receipt) := by
  simp [FvapiSpec.Store.callerBindings, FvapiSpec.Store.IssueEntryRetained, empty]

#print axioms production_issue_binding
#print axioms reviewed_issue_binding
#print axioms production_issue_named
#print axioms reviewed_issue_named
#print axioms production_empty_refused
#print axioms reviewed_empty_refused

end StoreIssueEntry
