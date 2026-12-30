import FvapiProof.Lookup.Reply
import FvapiProof.StoreNative.ReadClaims
import FvapiSelf.Lookup

/-! What a page behind a cursor says (`Fvapi.Lookup.matchesReply`; contract
`docs/contracts/U5-lookup.md` L8): V13's text by its names. -/
namespace FvapiProof.Lookup.Follow

open Fvapi.Json (Value)
open FvapiSpec.Lookup FvapiSpec.Store FvapiSpec.StoreReads
open FvapiProof.Lookup.Forms (at_json)
open FvapiProof.Store.Formats (field_equal member_equal)

section Text

variable (state : State) (query : Query) (engine number : String) (position : Nat) (page : Page)
  (handle : Option String)

theorem text_snapshot : field (cursorText state query engine number position page handle)
    "snapshot" = summary state := by
  rw [field, cursorText, at_json]
  rfl

theorem text_total : field (cursorText state query engine number position page handle) "total" =
    .int page.total := by
  rw [field, cursorText, at_json]
  rfl

theorem text_items : field (cursorText state query engine number position page handle) "items" =
    .arr page.items := by
  rw [field, cursorText, at_json]
  rfl

theorem text_cursor : member (cursorText state query engine number position page handle)
    "next_cursor" = handle.map .str := by
  rw [cursorText, at_json]
  cases handle <;> rfl

theorem matches_text : Fvapi.Lookup.matchesReply
    (cursorText state query engine number position page handle) =
      matchesText page.total page.items handle := by
  unfold Fvapi.Lookup.matchesReply matchesText
  rw [← field_equal, ← field_equal, ← member_equal, text_total, text_items, text_cursor]
  cases handle <;> rfl

end Text

/-! ## Pages in a row -/

theorem run_map {α β : Type} (f : α → β) (page : Told) (list : List α) :
    run page (list.map f) = (run page list).map f := by
  unfold run
  rw [← List.map_drop, ← List.map_take]

/-- What a page holds of its list's items: those from its place on, a cursor where more follow. -/
theorem page_says {items : List Value} {page : Told} {text : Page} {limit budget : Nat}
    {size : List Value → Bool → Nat} (exact : PageExact items page.position limit budget size text)
    (value : arrayAt page.value "items" = text.items)
    (next : page.next.isSome ↔ text.next.isSome) :
    text.items = run page items ∧ (page.next = none ↔ items.length ≤ page.ends) := by
  obtain ⟨-, -, -, inside, -, is, -, -, cursor, -, -⟩ := exact
  constructor
  · rw [run, value]
    exact is
  · rw [← Option.isNone_iff_eq_none, ← Option.not_isSome, Bool.not_eq_true', ← Bool.not_eq_true,
      next, cursor, Told.ends, value, List.length_drop]
    split
    · simp only [Option.isSome_some, not_true_eq_false, false_iff]
      omega
    · simp only [Option.isSome_none, Bool.false_eq_true, not_false_eq_true, true_iff]
      omega

/-- Runs of a list, each from where the one before ended, the last one to its end = the list. -/
theorem trail_whole {α : Type} {list : List α} : ∀ {start : Nat} {trail : List Told},
    Trail start trail → (∀ page ∈ trail, page.next = none → list.length ≤ page.ends) →
    (trail.map fun page => run page list).flatten = list.drop start
  | _, _, .last (page := page) none', ends => by
    have all := ends page (List.mem_cons_self ..) none'
    unfold Told.ends at all
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    unfold run
    exact List.take_of_length_le (by rw [List.length_drop]; omega)
  | _, _, .on (page := page) rest, ends => by
    rw [List.map_cons, List.flatten_cons,
      trail_whole rest fun other inside => ends other (List.mem_cons_of_mem _ inside)]
    unfold run Told.ends
    rw [← List.drop_drop]
    exact List.take_append_drop ..

theorem followed : FvapiSelf.Lookup.Followed := by
  intro hash dir limits engine cell opening found ground cells brought
  have each : ∀ page ∈ cell.told, page.opening = opening →
      Fvapi.Lookup.matchesReply page.value =
          matchesText found.length ((run page found).map entryValue) page.next ∧
        (page.next = none ↔ found.length ≤ page.ends) := by
    intro page there is
    subst is
    obtain ⟨snapshot, collection, chosen, items, -, -, -, own, read, all⟩ :=
      FvapiProof.Store.ReadClaims.pages hash dir limits engine cell ground cells page there
    obtain ⟨matched, rfl⟩ := own found brought
    obtain rfl := FvapiProof.Store.ReadCell.found_items matched read
    obtain ⟨-, -, -, text, exact, value, -, next, -⟩ := all page there rfl
    have says := page_says exact (by rw [value, FvapiProof.Store.ReadCell.text_items]) next
    rw [List.length_map] at says
    refine ⟨?_, says.2⟩
    have total : text.total = (chosen.map entryValue).length := exact.2.2.2.2.1
    rw [List.length_map] at total
    rw [← run_map, ← says.1, ← total]
    conv => lhs; rw [value]
    exact matches_text ..
  refine ⟨each, fun trail row told => ?_⟩
  have whole := trail_whole row fun page inside none' =>
    (each page (told page inside).1 (told page inside).2).2.mp none'
  rwa [List.drop_zero] at whole

end FvapiProof.Lookup.Follow
