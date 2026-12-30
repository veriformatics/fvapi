import FvapiProof.Hash
import FvapiProof.Store.ReadTells

/-! What the readers of a store are told + keep, page after page (contract
`docs/contracts/U4B-native.md` § 4, O7 *Readers*): five of the claims of
`FvapiSelf/StoreNative.lean`, from what every read cell keeps (`ReadTells.all_kept`); the other
three = `ReadRoot.views`, `ReadLists.lists`, `ReadLists.firsts`. -/
namespace FvapiProof.Store.ReadClaims

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreReads
open FvapiSpec.StoreModel
open Fvapi.Json (Value)
open Fvapi.Store (BoundCollection PageItem PageQuery ReadPin ReadState RuntimeError SealedRoot
  cursorPageValue purposeOfCollection)
open FvapiProof.Store.ReadCell
open FvapiProof.Store.ReadKept
open FvapiProof.Store.ReadLists
open FvapiProof.Store.ReadPages (listOf)
open FvapiProof.Store.ReadTells
open FvapiProof.Store.ReadTexts

theorem within : FvapiSelf.StoreNative.Within := by
  intro hash dir limits engine cell ground cells
  obtain ⟨books, marks, kept⟩ := all_kept ground cells
  refine ⟨kept.fits, kept.pins, kept.released, ?_, kept.once, ?_⟩
  · rw [kept.cursors, kept.good, List.map_reverse, List.map_map, List.map_map]
    refine congrArg List.reverse (List.map_congr_left fun mark inside => ?_)
    exact (kept.handle inside).symm
  · intro bound inside
    obtain ⟨mark, there, rfl⟩ := (kept.collections bound).mp inside
    refine ⟨(mark.page, mark.over), ?_, (kept.opened _ (kept.marked mark there).2.2).number.symm⟩
    rw [kept.good]
    exact List.mem_map_of_mem (f := fun mark : Mark => (mark.page, mark.over)) there

theorem follows : FvapiSelf.StoreNative.Follows := by
  intro hash dir limits engine cell query handle now ground cells
  obtain ⟨books, marks, kept⟩ := all_kept ground cells
  constructor
  · intro page over good named alive caller collection filter
    obtain ⟨mark, inside, rfl, rfl⟩ := kept.marks_of good
    rcases kept.leads inside named query.caller query.collection query.filter now with
      ⟨-, led⟩ | ⟨no, -⟩
    · exact ⟨mark.bound, led, (kept.opened _ (kept.marked mark inside).2.2).number⟩
    · exact absurd ⟨alive, caller, collection, filter⟩ no
  · intro none
    by_cases there : ∃ mark ∈ marks, mark.page.next = some handle
    · obtain ⟨mark, inside, named⟩ := there
      rcases kept.leads inside named query.caller query.collection query.filter now with
        ⟨⟨alive, caller, collection, filter⟩, -⟩ | ⟨-, refused⟩
      · refine absurd ?_ (none mark.page mark.over ?_ named alive)
        · rw [caller, collection, filter]
        · rw [kept.good]
          exact List.mem_map_of_mem (f := fun mark : Mark => (mark.page, mark.over)) inside
      · exact refused
    · exact kept.lost (fun mark inside named => there ⟨mark, inside, named⟩) _ _ _ _

theorem routes : FvapiSelf.StoreNative.Routes := by
  intro hash dir limits engine cell route handle ground cells
  obtain ⟨books, marks, kept⟩ := all_kept ground cells
  dsimp only
  constructor
  · intro page over good named
    obtain ⟨mark, inside, rfl, rfl⟩ := kept.marks_of good
    have says := kept.says inside
    have opened := kept.opened _ (kept.marked mark inside).2.2
    obtain ⟨collection, -, -, -, given, -⟩ := opened.read
    have name := purpose_injective given says.collection
    have purposed := (purpose_is collection).symm.trans given
    cases purpose : collectionPurpose collection with
    | none =>
      rw [purpose] at purposed
      cases purposed
    | some own =>
      rw [purpose] at purposed
      have is : fromPurpose own = mark.bound.context.purpose := Option.some.inj purposed
      have route' : mark.bound.context.consumingRoute = PurposeRoute own := by
        obtain ⟨id, members, made⟩ := opened.made
        have := congrArg (fun bound : BoundCollection => bound.context.consumingRoute) made
        refine this.trans ?_
        show Fvapi.Store.PurposeRoute mark.bound.context.purpose = _
        rw [← is]
        cases own <;> rfl
      have finds := kept.finds inside named
      refine ⟨collection, own, name, purpose, fun same => ?_, fun other => ?_⟩
      · unfold ReadState.about
        rw [finds]
        dsimp only [Mark.cursor]
        rw [route', same, ← name, ← purpose_named given, says.filter]
        simp
        rfl
      · unfold ReadState.about
        rw [finds]
        dsimp only [Mark.cursor]
        rw [route']
        simp [Ne.symm other]
        rfl
  · intro free
    unfold ReadState.about
    rw [kept.misses fun mark inside named => free ⟨(mark.page, mark.over), by
      rw [kept.good]
      exact List.mem_map_of_mem (f := fun mark : Mark => (mark.page, mark.over)) inside, named⟩]
    rfl

theorem grants : FvapiSelf.StoreNative.Grants := by
  intro hash dir limits engine cell ground cells
  obtain ⟨books, marks, kept⟩ := all_kept ground cells
  refine ⟨?_, ?_, ?_⟩
  · intro root number _
    rcases kept.view root number with ⟨taken, no⟩ | ⟨free, ⟨full, no⟩ | ⟨room, made⟩⟩
    · rw [no]
      exact .inl ⟨taken, rfl⟩
    · rw [no]
      exact .inr ⟨free, .inl ⟨full, rfl⟩⟩
    · rw [made]
      exact .inr ⟨free, .inr ⟨Nat.not_lt.mpr room, rfl⟩⟩
  · intro query behind bound position there
    obtain ⟨told, -, booked, place, -⟩ := kept.resumed query behind bound position there
    have opened := kept.opened _ booked
    obtain ⟨bound', booked', says⟩ := kept.told _ told
    cases kept.unique booked booked' rfl
    obtain ⟨selected, chosen, -, -⟩ := says.made
    have inside := (chosen_ends opened ground chosen).1
    obtain ⟨-, -, items, -, -, values, -⟩ := opened.read
    have total := (opened.length ground values).1
    have reached : ¬ items.length < position := by
      rw [place, says.ends chosen]
      omega
    rw [ReadPages.bound_page values]
    by_cases bad : query.limit = 0 ∨ 1000 < query.limit ∨ query.budget = 0 ∨
        maxNumber < query.budget
    · refine .inl ⟨bad, ?_⟩
      rw [ite_eq_left]
      · rfl
      · rcases bad with bad | bad | bad | bad
        · exact .inl bad
        · exact .inr (.inl bad)
        · exact .inr (.inr (.inl bad))
        · exact .inr (.inr (.inr (.inl bad)))
    · refine .inr ⟨bad, ?_⟩
      rw [ite_eq_right]
      · rfl
      · rintro (is | is | is | is | is)
        · exact bad (.inl is)
        · exact bad (.inr (.inl is))
        · exact bad (.inr (.inr (.inl is)))
        · exact bad (.inr (.inr (.inr is)))
        · exact reached is
  · intro query behind opening bound position page now drawn chosen
    have outcome := place_is ground kept chosen now drawn
    dsimp only
    generalize cell.reads.place limits (behind.bind Told.next) bound position page now drawn =
      placed at outcome
    cases outcome with
    | refused first => exact ⟨first, nofun, nofun⟩
    | more first more used => exact ⟨first, fun _ => ⟨more, used⟩, nofun⟩
    | last first last =>
      refine ⟨first, nofun, ?_⟩
      rintro reads value handle ⟨⟩ is
      rw [page_cursor] at is
      cases is
    | cursor first more is before fresh =>
      refine ⟨first, nofun, ?_⟩
      rintro reads value handle ⟨⟩ told
      rw [page_cursor] at told
      cases told
      exact ⟨_, _, is, before, fresh⟩

theorem pages : FvapiSelf.StoreNative.Pages := by
  intro hash dir limits engine cell ground cells one there
  obtain ⟨books, marks, kept⟩ := all_kept ground cells
  obtain ⟨bound, booked, -⟩ := kept.told one there
  have opened := kept.opened _ booked
  obtain ⟨collection, chosen, items, name, purposed, values, read, own⟩ := opened.read
  refine ⟨seen engine one.opening.root, collection, chosen, items, opened.shown, seen_is, name,
    own, read, ?_⟩
  intro told there' same
  obtain ⟨bound', booked', says⟩ := kept.told told there'
  obtain rfl : bound = bound' :=
    congrArg Prod.snd (kept.unique booked booked' (congrArg Opening.number same.symm))
  refine ⟨says.caller.trans opened.caller, says.filter.trans opened.filters,
    purpose_injective says.collection opened.purpose, ?_⟩
  obtain ⟨selected, page, more, value⟩ := says.made
  have total := (opened.length ground values).1
  have text : ∀ handle, cursorPageValue bound told.position selected.items handle =
      cursorText (toState one.opening.root.state) (asked one.opening.query collection) engine
        one.opening.number told.position ⟨selected.items, selected.next, items.length⟩ handle := by
    intro handle
    rw [cursor_text (purpose_named purposed) told.position selected.items selected.next handle,
      opened.root, opened.caller, opened.filters, opened.instance', opened.number, total]
    rfl
  have whole : toPage selected = ⟨selected.items, selected.next, items.length⟩ := by
    rw [← total, ← chosen_total opened ground page]
    rfl
  refine ⟨toPage selected, opened.chosen name values page, ?_, ?_, ?_, says.wide⟩
  · rw [value, whole]
    exact text told.next
  · rw [value, text told.next]
    refine text_width _ _ _ _ _ _ opened.wide opened.wide ?_ says.wide ?_
    · rw [more]
      show selected.next.isSome = (if selected.next.isSome = true then
        some (String.ofList (List.replicate 32 '0')) else none).isSome
      cases selected.next.isSome <;> rfl
    · intro handle is
      split at is <;> cases is
      exact zeros_wide
  · rw [more]
    rfl

/-- Pages in a row hold what there is from the first one's place on. -/
theorem trail_items {items : List Value} {size : Nat → List Value → Bool → Nat} {position : Nat}
    {trail : List Told} (row : Trail position trail)
    (pages : ∀ told ∈ trail, ∃ page, PageExact items told.position told.query.limit
      told.query.budget (size told.position) page ∧ arrayAt told.value "items" = page.items ∧
        (told.next.isSome ↔ page.next.isSome)) :
    (trail.map fun page => arrayAt page.value "items").flatten = items.drop position := by
  induction row with
  | @last told over =>
    obtain ⟨page, exact, is, more⟩ := pages told List.mem_cons_self
    obtain ⟨-, -, -, -, -, taken, -, fits, next, -⟩ := exact
    have none : ¬ page.items.length < (items.drop told.position).length := by
      intro follows
      rw [ite_eq_left follows] at next
      rw [over, next] at more
      exact absurd (more.mpr rfl) nofun
    show arrayAt told.value "items" ++ [] = _
    rw [List.append_nil, is, taken, List.take_of_length_le (by omega)]
  | @on told rest _ others =>
    obtain ⟨page, exact, is, -⟩ := pages told List.mem_cons_self
    obtain ⟨-, -, -, -, -, taken, -⟩ := exact
    have ends : told.ends = told.position + page.items.length := by
      unfold Told.ends
      rw [is]
    show arrayAt told.value "items" ++ _ = _
    rw [others fun told inside => pages told (List.mem_cons_of_mem _ inside), is, ends,
      ← List.drop_drop]
    conv => lhs; lhs; rw [taken]
    exact List.take_append_drop _ _

theorem trail_one {position : Nat} {trail : List Told} (row : Trail position trail) :
    ∃ one, one ∈ trail := by
  cases row <;> exact ⟨_, List.mem_cons_self⟩

theorem whole : FvapiSelf.StoreNative.Whole := by
  intro hash dir limits engine cell opening trail ground cells row told
  obtain ⟨one, inside⟩ := trail_one row
  obtain ⟨there, rfl⟩ := told one inside
  obtain ⟨snapshot, collection, chosen, items, shown, seen, name, own, read, all⟩ :=
    pages hash dir limits engine cell ground cells one there
  refine ⟨snapshot, collection, chosen, shown, seen, name, own, ?_⟩
  rw [trail_items (items := items) (size := fun position => cursorSize snapshot.state
    (asked one.opening.query collection) engine one.opening.number position items.length) row ?_,
    List.drop_zero]
  · exact read
  · intro other inside
    obtain ⟨there, same⟩ := told other inside
    obtain ⟨-, -, -, page, exact, value, -, more, -⟩ := all other there same
    refine ⟨page, exact, ?_, more⟩
    rw [value, text_items]

/-! ## The sixteen bytes of a cursor -/

open FvapiSpec.StoreServe (Drew) in
/-- A draw after these calls. On its way it has less than sixteen bytes, from 65 calls for each of
them at the most, + however it goes on from there, the whole is a reviewed one. -/
def Drawn (calls : List (FvapiSpec.StoreNative.Call × FvapiSpec.StoreNative.Reply)) :
    Except (Option ByteArray) Fvapi.Store.Draw → Prop
  | .ok draw => draw.got.size < 16 ∧ draw.ended ≤ 64 ∧
      calls.length ≤ 65 * draw.got.size + draw.ended ∧
      ∀ rest tape, Drew draw.ended draw.got.data.toList rest tape → Drew 0 [] (calls ++ rest) tape
  | .error result => Drew 0 [] calls [match result with
    | some bytes => .candidate (Fvapi.Hash.hex bytes) | none => .unavailable]

theorem hex_is (bytes : ByteArray) :
    Fvapi.Hash.hex bytes = String.ofList (FvapiSpec.Hash.hexChars bytes.data.toList) := by
  rw [← FvapiProof.Hash.hex_exact, String.ofList_toList]

theorem drawing {calls : List (FvapiSpec.StoreNative.Call × FvapiSpec.StoreNative.Reply)}
    {state : Except (Option ByteArray) Fvapi.Store.Draw} (is : Drawing calls state)
    (answers : ∀ call ∈ calls, (∃ code, call.2 = .errno code) ∨
      ∃ count bytes, call = (.random count, .bytes bytes) ∧ bytes.length ≤ count) :
    Drawn calls state := by
  induction is with
  | starts => exact ⟨by decide, by decide, by decide, fun rest tape drew => drew⟩
  | @on calls draw reply before earlier =>
    obtain ⟨few, tries, long, goes⟩ :=
      earlier fun call inside => answers call (List.mem_append_left _ inside)
    have answer := answers _ (List.mem_append_right _ (List.mem_singleton_self _))
    have lost : ∀ {reply}, (reply = .bytes [] ∨ (∃ code, code ≠ 4 ∧ reply = .errno code) ∨
        draw.ended = 64 ∧ reply = .errno 4) →
        Drawn (calls ++ [(.random (16 - draw.got.size), reply)]) (.error none) :=
      fun why => goes _ _ (.lost why .nothing)
    have longer : ∀ call, (calls ++ [call]).length = calls.length + 1 := fun _ => by simp
    cases reply with
    | errno code =>
      by_cases ended : code = 4
      · subst ended
        have heard : draw.hears (some (.errno 4)) = if draw.ended < 64 then
          .ok { draw with ended := draw.ended + 1 } else .error none := rfl
        rw [heard]
        by_cases again : draw.ended < 64
        · rw [ite_eq_left again]
          refine ⟨few, again, ?_, fun rest tape drew => ?_⟩
          · rw [longer]
            exact Nat.succ_le_succ long
          · rw [List.append_assoc]
            exact goes _ _ (.again again drew)
        · rw [ite_eq_right again]
          exact lost (.inr (.inr ⟨by omega, rfl⟩))
      · have heard : draw.hears (some (.errno code)) = .error none := by
          unfold Fvapi.Store.Draw.hears
          split <;> simp_all
        rw [heard]
        exact lost (.inr (.inl ⟨code, ended, rfl⟩))
    | bytes bytes =>
      have fits : bytes.size ≤ 16 - draw.got.size := by
        rcases answer with ⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩, fits⟩
        exact fits
      have size : (draw.got ++ bytes).size = draw.got.size + bytes.size := ByteArray.size_append
      have list : (draw.got ++ bytes).data.toList = draw.got.data.toList ++ bytes.data.toList := by
        rw [ByteArray.data_append, Array.toList_append]
      have heard : draw.hears (some (.bytes bytes)) = if bytes.isEmpty then .error none else
        if (draw.got ++ bytes).size < 16 then .ok { got := draw.got ++ bytes }
        else .error (some (draw.got ++ bytes)) := rfl
      rw [heard]
      by_cases none : bytes.isEmpty = true
      · rw [ite_eq_left none]
        have none : bytes.data.toList = [] := by
          have : bytes.size = 0 := by simpa [ByteArray.isEmpty] using none
          exact List.length_eq_zero_iff.mp this
        refine lost (.inl ?_)
        show FvapiSpec.StoreNative.Reply.bytes bytes.data.toList = _
        rw [none]
      · rw [ite_eq_right none]
        have some : 0 < bytes.size := by
          have : bytes.size ≠ 0 := by simpa [ByteArray.isEmpty] using none
          omega
        by_cases more : (draw.got ++ bytes).size < 16
        · rw [ite_eq_left more]
          refine ⟨more, Nat.zero_le _, ?_, fun rest tape drew => ?_⟩
          · rw [longer]
            show _ ≤ 65 * (draw.got ++ bytes).size + 0
            omega
          · rw [List.append_assoc]
            refine goes _ _ (.part ?_ ?_ (list ▸ drew))
            · exact fun empty => by
                have : bytes.size = 0 := congrArg List.length empty
                omega
            · show draw.got.size + bytes.size < 16
              omega
        · rw [ite_eq_right more]
          show FvapiSpec.StoreServe.Drew 0 [] _ [.candidate (Fvapi.Hash.hex (draw.got ++ bytes))]
          rw [hex_is, list]
          refine goes _ _ (.whole ?_ .nothing)
          show draw.got.size + bytes.size = 16
          omega
    | _ => rcases answer with ⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩, _⟩

theorem draws : FvapiSelf.StoreNative.Draws := by
  intro calls state is answers
  have drawn := drawing is answers
  refine ⟨fun draw same => ?_, fun bytes same => ?_, fun same => ?_⟩
  · subst same
    obtain ⟨few, tries, long, -⟩ := drawn
    omega
  · subst same
    exact drawn
  · subst same
    exact drawn

end FvapiProof.Store.ReadClaims
