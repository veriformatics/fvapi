import Fvapi.Serve.Core
import FvapiProof.Http.Head
import FvapiProof.Wire.Request
import FvapiSpec.Serve

/-! Where a request goes + what its head alone refuses (domain Serve, claims `Routes`,
`Early`). -/
namespace FvapiProof.Serve

open Fvapi.Http Fvapi.Serve FvapiSpec.Serve
open Fvapi.Wire hiding Bytes

/-! ## Path + query -/

theorem run_all {p : UInt8 → Bool} {a : Bytes} (all : a.all p) :
    a.takeWhile p = a ∧ a.dropWhile p = [] := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons x a ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    simp [all.1, ih all.2]

theorem splits {target path query : Bytes} (is : Splits target path query) :
    pathOf target = path ∧ queryOf target = query := by
  obtain ⟨clean, rfl | ⟨rfl, rfl⟩⟩ := is
  · have all : path.all (· != 63) := List.all_eq_true.mpr fun b h => by
      simpa using fun same : b = 63 => clean (same ▸ h)
    have parts := Http.run_stops all (b := 63) (by decide) query
    simp only [pathOf, queryOf, parts]
    exact ⟨trivial, rfl⟩
  · have all : target.all (· != 63) := List.all_eq_true.mpr fun b h => by
      simpa using fun same : b = 63 => clean (same ▸ h)
    have parts := run_all all
    simp only [pathOf, queryOf, parts]
    exact ⟨trivial, rfl⟩

theorem splits_own (target : Bytes) : Splits target (pathOf target) (queryOf target) := by
  have whole := List.takeWhile_append_dropWhile (p := (· != 63)) (l := target)
  refine ⟨fun h => ?_, ?_⟩
  · have := List.all_eq_true.mp (Http.all_takeWhile (· != 63) target) _ h
    simp at this
  · have first := Http.head_dropWhile (· != 63) target
    unfold queryOf
    cases behind : target.dropWhile (· != 63) with
    | nil =>
      rw [behind, List.append_nil] at whole
      exact .inr ⟨whole.symm, rfl⟩
    | cons b rest =>
      rw [behind] at first whole
      have : b = 63 := by simpa using first
      subst this
      exact .inl whole.symm

/-! ## Segments -/

theorem fits_iff {pattern : List (Option String)} {segments captures : List Bytes} :
    fits pattern segments = some captures ↔ Fits pattern segments captures := by
  induction pattern generalizing segments captures with
  | nil =>
    cases segments with
    | nil => exact ⟨fun is => Option.some.inj is ▸ .done, fun | .done => rfl⟩
    | cons => exact ⟨fun is => by simp [fits] at is, fun is => by cases is⟩
  | cons part pattern ih =>
    cases segments with
    | nil => cases part <;> exact ⟨fun is => by simp [fits] at is, fun is => by cases is⟩
    | cons segment segments =>
      cases part with
      | some word =>
        rw [fits]
        constructor
        · intro is
          split at is
          · rename_i same
            exact same ▸ .word (ih.mp is)
          · simp at is
        · intro is
          cases is with
          | word rest => rw [ite_eq_left rfl, ih.mpr rest]
      | none =>
        rw [fits]
        constructor
        · intro is
          split at is
          · simp at is
          · rename_i some
            obtain ⟨captures, rest, rfl⟩ := Option.map_eq_some_iff.mp is
            exact .capture some (ih.mp rest)
        · intro is
          cases is with
          | capture some rest => rw [ite_eq_right some, ih.mpr rest, Option.map_some]

theorem pieces_clean {x : UInt8} {text : Bytes} : ∀ piece ∈ text.splitOn x, x ∉ piece := by
  induction text with
  | nil => simp [List.splitOn_nil]
  | cons y text ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · intro piece h
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact ih piece h
    · rename_i other
      cases parts : text.splitOn x with
      | nil => exact absurd parts (List.splitOn_ne_nil x text)
      | cons first more =>
        rw [parts] at ih
        intro piece h
        rw [List.modifyHead_cons] at h
        rcases List.mem_cons.mp h with rfl | h
        · intro inside
          rcases List.mem_cons.mp inside with rfl | inside
          · simp at other
          · exact ih first List.mem_cons_self inside
        · exact ih piece (List.mem_cons_of_mem _ h)

theorem joined (x : UInt8) (first : Bytes) (more : List Bytes) :
    [x].intercalate (first :: more) = first ++ more.flatMap (x :: ·) := by
  induction more generalizing first with
  | nil => simp [List.intercalate]
  | cons next more ih =>
    rw [List.intercalate_cons_cons, ih, List.flatMap_cons]
    simp

theorem split_iff {path : Bytes} {segments : List Bytes} :
    path.splitOn 47 = [] :: segments ↔
      (∀ segment ∈ segments, 47 ∉ segment) ∧ path = segments.flatMap (47 :: ·) := by
  constructor
  · intro is
    refine ⟨fun segment h => pieces_clean segment (is ▸ List.mem_cons_of_mem _ h), ?_⟩
    have := List.intercalate_splitOn (xs := path) 47
    rw [is, joined, List.nil_append] at this
    exact this.symm
  · rintro ⟨clean, rfl⟩
    have := List.splitOn_intercalate (ls := [] :: segments) 47 (fun l h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact clean l h) (by simp)
    rwa [joined, List.nil_append] at this

/-! ## The table -/

def tried (head : Head) (segments : List Bytes) (row : String × List (Option String) × Route) :
    Option (Route × List Bytes) :=
  if head.method = ascii row.1 then (fits row.2.1 segments).map (row.2.2, ·) else none

theorem tried_iff {head : Head} {path : Bytes} {segments : List Bytes}
    (split : path.splitOn 47 = [] :: segments) {row : String × List (Option String) × Route}
    {made : Route × List Bytes} : tried head segments row = some made ↔
      ∃ captures, made = (row.2.2, captures) ∧ Row head path row captures := by
  constructor
  · intro is
    unfold tried at is
    split at is
    · rename_i method
      obtain ⟨captures, own, rfl⟩ := Option.map_eq_some_iff.mp is
      exact ⟨captures, rfl, method, segments, fits_iff.mp own, split_iff.mp split⟩
    · simp at is
  · rintro ⟨captures, rfl, method, segments', own, shape⟩
    have := split.symm.trans (split_iff.mpr shape)
    simp only [List.cons.injEq, true_and] at this
    subst this
    rw [tried, ite_eq_left method, fits_iff.mpr own, Option.map_some]

theorem find_iff {head : Head} {result : Option (Route × List Bytes)} :
    find head = result ↔ Finds head (pathOf head.target) result := by
  generalize whole : pathOf head.target = path
  have shape : find head = match path.splitOn 47 with
      | [] :: segments => routes.findSome? (tried head segments)
      | _ => none := by rw [← whole]; rfl
  have no_row : (∀ segments, path.splitOn 47 ≠ [] :: segments) →
      ∀ row captures, ¬Row head path row captures := by
    rintro other row captures ⟨_, segments, _, form⟩
    exact other segments (split_iff.mpr form)
  cases result with
  | none =>
    rw [shape]
    split
    · rename_i segments split
      rw [List.findSome?_eq_none_iff]
      constructor
      · refine fun none => .nowhere fun row h captures own => ?_
        have := none row h
        rw [(tried_iff split).mpr ⟨captures, rfl, own⟩] at this
        simp at this
      · rintro (_ | none) row h
        cases is : tried head segments row with
        | none => rfl
        | some made =>
          obtain ⟨captures, _, own⟩ := (tried_iff split).mp is
          exact absurd own (none row h captures)
    · rename_i other
      exact ⟨fun _ => .nowhere fun row _ captures => no_row other row captures, fun _ => rfl⟩
  | some made =>
    rw [shape]
    split
    · rename_i segments split
      rw [List.findSome?_eq_some_iff]
      constructor
      · rintro ⟨before, row, after, table, own, first⟩
        obtain ⟨captures, rfl, really⟩ := (tried_iff split).mp own
        refine .found table really fun other h captures no => ?_
        have := first other h
        rw [(tried_iff split).mpr ⟨captures, rfl, no⟩] at this
        simp at this
      · intro is
        cases is with
        | @found before after row captures table own first =>
          refine ⟨before, row, after, table, (tried_iff split).mpr ⟨captures, rfl, own⟩, ?_⟩
          intro other h
          cases is : tried head segments other with
          | none => rfl
          | some made =>
            obtain ⟨captures, _, no⟩ := (tried_iff split).mp is
            exact absurd no (first other h captures)
    · rename_i other
      constructor
      · intro is
        simp at is
      · intro is
        cases is with
        | found _ own => exact absurd own (no_row other _ _)

/-! ## The head's own refusals -/

theorem early_iff {route : Route} {query : ByteArray} {length : Nat} {result : Option Failure} :
    early route query length = result ↔ Early route query length result := by
  constructor
  · rintro rfl
    have stage := Wire.query_sound query
    unfold early
    rw [Wire.tables_exact]
    cases parse : parseQuery query with
    | error failure => exact .query (parse ▸ stage)
    | ok pairs =>
      rw [parse] at stage
      simp only
      cases mode : (FvapiSpec.Wire.reviewedTable route).requestMode with
      | none =>
        simp only
        split
        · rename_i zero
          exact .fine stage (by rw [mode, zero]; exact Nat.le_refl _)
        · exact .noBody stage mode (by omega)
      | bytes =>
        simp only
        split
        · rename_i short
          exact .fine stage (by rw [mode]; exact short)
        · exact .longBytes stage mode (by omega)
      | json =>
        simp only
        split
        · rename_i short
          exact .fine stage (by rw [mode]; exact short)
        · exact .longJson stage mode (by omega)
  · intro is
    unfold early
    rw [Wire.tables_exact]
    cases is with
    | query stage => rw [Wire.query_complete stage]
    | noBody stage mode some =>
      rw [Wire.query_complete stage, mode]
      simp only
      rw [ite_eq_right (by omega)]
    | longBytes stage mode long =>
      rw [Wire.query_complete stage, mode]
      simp only
      rw [ite_eq_right (by omega)]
    | longJson stage mode long =>
      rw [Wire.query_complete stage, mode]
      simp only
      rw [ite_eq_right (by omega)]
    | fine stage short =>
      rw [Wire.query_complete stage]
      cases mode : (FvapiSpec.Wire.reviewedTable route).requestMode with
      | none =>
        rw [mode] at short
        simp only at short ⊢
        rw [ite_eq_left (by omega)]
      | bytes =>
        rw [mode] at short
        simp only at short ⊢
        rw [ite_eq_left short]
      | json =>
        rw [mode] at short
        simp only at short ⊢
        rw [ite_eq_left short]

/-- What the head refuses the whole request refuses too, with the same failure: but for a long JSON
body, which this service alone refuses by its length. -/
theorem early_decides {route : Route} {query : ByteArray} {length : Nat} {failure : Failure}
    {body : ByteArray} (is : Early route query length (some failure)) (size : body.size = length)
    (short : (FvapiSpec.Wire.reviewedTable route).requestMode = .json → length ≤ 1048576) :
    FvapiSpec.Wire.RequestOutcome route query body (.error failure) := by
  cases is with
  | query stage => exact .queryError stage
  | noBody stage mode some =>
    exact .bodyError stage (mode ▸ .noneBad (by omega))
  | longBytes stage mode long =>
    exact .bodyError stage (mode ▸ .bytesLong (by omega))
  | longJson _ mode long =>
    have := short mode
    omega

end FvapiProof.Serve
