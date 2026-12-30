import FvapiProof.Store.ReadKept

/-! A page told to a reader (contract `docs/contracts/U4B-native.md` § 4, O7 *Readers*): what its
hold comes to, exactly, and what the readers share afterwards; so for every cell that they bring
about. -/
namespace FvapiProof.Store.ReadTells

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreReads
open FvapiSpec.StoreModel
open Fvapi.Json (Value)
open Fvapi.Store (BoundCollection PageQuery ReadPin ReadState RuntimeError SealedRoot
  cursorPageValue purposeOfCollection)
open FvapiProof.Store.ReadCell
open FvapiProof.Store.ReadKept
open FvapiProof.Store.ReadTexts

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String} {cell : Cell} {books : List (Opening × BoundCollection)} {marks : List Mark}

/-! ## The page before its hold -/

/-- A first page's collection takes its number with the page. -/
def lasting (behind : Option Told) (opening : Opening) (bound : BoundCollection) :
    BoundCollection :=
  if behind.isNone then numbered bound opening.number else bound

/-- A chosen page belongs to a collection as it will be kept. -/
structure Ready (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath)
    (limits : Fvapi.Store.Limits) (engine : String) (cell : Cell)
    (books : List (Opening × BoundCollection)) (query : PageQuery) (behind : Option Told)
    (opening : Opening) (bound : BoundCollection) (position : Nat) (page : Fvapi.Store.Page) :
    Prop where
  opened : Opened hash dir limits engine opening bound
  chosen : bound.page hash position query.limit query.budget = .ok page
  place : position = (behind.map Told.ends).getD 0
  caller : query.caller = bound.context.caller
  filter : query.filter = bound.context.filters
  collection : purposeOfCollection query.collection = some bound.context.purpose
  first : behind = none → opening.number = numeral (cell.opened + 1)
  later : ∀ told, behind = some told →
    told ∈ cell.told ∧ told.next.isSome = true ∧ told.opening = opening ∧ (opening, bound) ∈ books

theorem ready_is (ground : Ground hash dir limits engine)
    (kept : Kept hash dir limits engine cell books marks) {query : PageQuery}
    {behind : Option Told} {opening : Opening} {bound : BoundCollection} {position : Nat}
    {page : Fvapi.Store.Page}
    (chosen : Chosen hash limits engine (Shown hash dir) cell query behind opening bound position
      page) :
    Ready hash dir limits engine cell books query behind opening (lasting behind opening bound)
      position page := by
  cases chosen with
  | first viewed ran =>
    have wide := numeral_hex (cell.opened + 1)
    generalize made : numeral (cell.opened + 1) = number at wide ⊢
    obtain ⟨opened, page⟩ := first_opens ground viewed ran wide
    exact ⟨opened, page, rfl, opened.caller.symm, opened.filters.symm, opened.purpose,
      fun _ => made.symm, fun _ none => absurd none.symm (Option.some_ne_none _)⟩
  | found viewed matched name same read ran =>
    have wide := numeral_hex (cell.opened + 1)
    generalize made : numeral (cell.opened + 1) = number at wide ⊢
    obtain ⟨opened, page⟩ := found_opens ground viewed matched name same read ran wide
    exact ⟨opened, page, rfl, opened.caller.symm, opened.filters.symm, opened.purpose,
      fun _ => made.symm, fun _ none => absurd none.symm (Option.some_ne_none _)⟩
  | later found page =>
    obtain ⟨told, next, booked, place, caller, filter, collection⟩ := kept.resumed _ _ _ _ found
    refine ⟨kept.opened _ booked, page, place, caller, filter, collection, nofun, ?_⟩
    rintro _ ⟨⟩
    exact ⟨told, next, rfl, booked⟩

/-! ## Its hold, exactly -/

/-- The store finds a page's cursor again, where the page ends, exactly as long as it stands. -/
theorem stands_is (kept : Kept hash dir limits engine cell books marks) {page : Told}
    {bound : BoundCollection} {held : String} (named : page.next = some held)
    (booked : (page.opening, bound) ∈ books) (now : Nat) :
    Fvapi.Store.cursor cell.reads.cursors now held bound.context = .valid page.ends ↔
      cell.stands page now := by
  unfold Fvapi.Store.cursor
  constructor
  · intro found
    by_cases there : ∃ mark ∈ marks, mark.page.next = some held
    · obtain ⟨mark, inside, named'⟩ := there
      rw [kept.finds inside named'] at found
      dsimp only at found
      split at found
      · rename_i same
        obtain ⟨⟨-, -, number, -⟩, alive⟩ := same
        have booked' := (kept.marked mark inside).2.2
        have same : mark.page.opening.number = page.opening.number := by
          rw [← (kept.opened _ booked').number, ← (kept.opened _ booked).number]
          exact number
        have same := kept.unique booked' booked same
        refine ⟨mark.page, mark.over, ?_, alive, named'.trans named.symm, congrArg Prod.fst same,
          Fvapi.Store.CursorResult.valid.inj found⟩
        rw [kept.good]
        exact List.mem_map_of_mem (f := fun mark : Mark => (mark.page, mark.over)) inside
      · cases found
    · rw [kept.misses fun mark inside named => there ⟨mark, inside, named⟩] at found
      cases found
  · rintro ⟨other, over, good, alive, next, opening, ends⟩
    obtain ⟨mark, inside, rfl, rfl⟩ := kept.marks_of good
    rw [kept.finds inside (next.trans named)]
    have booked' := (kept.marked mark inside).2.2
    have same : mark.bound = bound :=
      congrArg Prod.snd (kept.unique booked' booked (congrArg Opening.number opening))
    show (if Fvapi.Store.ContextEqual mark.bound.context bound.context ∧ now < mark.over then
      Fvapi.Store.CursorResult.valid mark.page.ends else .invalid) = _
    rw [same, ite_eq_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, alive⟩, ends]

/-- Why there is no room for one more cursor, in the order of the causes. -/
theorem room_is (kept : Kept hash dir limits engine cell books marks) {bound : BoundCollection}
    (valid : bound.context.Valid) {next : Nat} (small : next ≤ Fvapi.Store.maxNumber) (now : Nat) :
    cell.reads.room limits bound next now =
      if Fvapi.Store.maxNumber < now + limits.cursorLifetime then
        .error (.semantic (.overflow "cursor_expiry"))
      else if limits.cursorHandles < cell.usage.cursorCount + 1 then .error (.busy "cursor_handles")
      else if limits.cursorBytes < cell.usage.cursorBytes + bound.retained then
        .error (.busy "cursor_bytes")
      else if limits.pinnedBytes < cell.usage.pinnedBytes + bound.pinned then
        .error (.busy "pinned_bytes")
      else .ok () := by
  have count : cell.reads.cursors.length = cell.usage.cursorCount :=
    congrArg Fvapi.Store.Usage.cursorCount kept.usage
  have bytes : (cell.reads.cursors.map Fvapi.Store.Cursor.retainedBytes).sum =
      cell.usage.cursorBytes := congrArg Fvapi.Store.Usage.cursorBytes kept.usage
  have pinned : (cell.reads.cursors.map Fvapi.Store.Cursor.pinnedBytes).sum +
      (cell.reads.pins.map ReadPin.bytes).sum = cell.usage.pinnedBytes :=
    congrArg Fvapi.Store.Usage.pinnedBytes kept.usage
  have own : Fvapi.Store.cursorUsage cell.reads.cursors = ⟨0, 0, 0, cell.usage.cursorCount,
      cell.usage.cursorBytes, (cell.reads.cursors.map Fvapi.Store.Cursor.pinnedBytes).sum⟩ := by
    unfold Fvapi.Store.cursorUsage
    rw [count, bytes]
  unfold ReadState.room
  rw [ite_eq_right (not_not_intro valid)]
  by_cases expiry : Fvapi.Store.maxNumber < now + limits.cursorLifetime
  · rw [ite_eq_left expiry, ite_eq_left expiry]
  rw [ite_eq_right expiry, ite_eq_right expiry]
  dsimp only
  rw [kept.usage, own, reserve_is, reserve_is]
  by_cases one : limits.cursorHandles < cell.usage.cursorCount + 1
  · simp only [one, ↓reduceIte]
    rfl
  by_cases two : limits.cursorBytes < cell.usage.cursorBytes + bound.retained
  · simp only [one, two, ↓reduceIte]
    rfl
  by_cases three : limits.pinnedBytes < cell.usage.pinnedBytes + bound.pinned
  · simp only [one, two, three, ↓reduceIte]
    rfl
  have fourth : ¬ limits.pinnedBytes <
      (cell.reads.cursors.map Fvapi.Store.Cursor.pinnedBytes).sum + bound.pinned := by omega
  simp only [one, two, three, fourth, Nat.not_lt.mpr small, ↓reduceIte]

/-- What `place` does once the cursor that a page continues was found. -/
def placing (limits : Fvapi.Store.Limits) (reads : ReadState) (bound : BoundCollection)
    (position : Nat) (selected : Fvapi.Store.Page) (next now : Nat) (drawn : List String) :
    Except RuntimeError (Option (ReadState × Value)) := do
  reads.room limits bound next now
  let some handle := drawn.find? fun handle => !reads.cursors.any (·.handle == handle) |
    if drawn.length < 8 then return none else throw (.semantic .collisionExhausted)
  let reads ← reads.install limits bound next now handle
  return some (reads, cursorPageValue bound position selected.items (some handle))

/-- Once a first page has its number. -/
def onward (limits : Fvapi.Store.Limits) (reads : ReadState) (continued : Option String)
    (bound : BoundCollection) (position : Nat) (selected : Fvapi.Store.Page) (now : Nat)
    (drawn : List String) : Except RuntimeError (Option (ReadState × Value)) := do
  let some next := selected.next |
    return some (reads, cursorPageValue bound position selected.items none)
  if let some held := continued then
    let .valid found := Fvapi.Store.cursor reads.cursors now held bound.context |
      throw (.semantic .invalid)
    if found ≠ position then throw (.semantic .invalid)
  placing limits reads bound position selected next now drawn

/-- The read state in which a chosen page is told. -/
def counted (cell : Cell) (behind : Option Told) : ReadState :=
  if behind.isNone then { cell.reads with lastCollection := cell.opened + 1 } else cell.reads

theorem place_first (kept : Kept hash dir limits engine cell books marks) {opening : Opening}
    (number : opening.number = numeral (cell.opened + 1)) (bound : BoundCollection)
    (position : Nat) (page : Fvapi.Store.Page) (now : Nat) (drawn : List String) :
    cell.reads.place limits none bound position page now drawn =
      if Fvapi.Store.maxNumber ≤ cell.opened then
        .error (.semantic (.overflow "collection_id"))
      else onward limits (counted cell none) none (lasting none opening bound) position page now
        drawn := by
  have small : cell.opened ≤ Fvapi.Store.maxNumber := kept.small
  unfold ReadState.place
  by_cases full : Fvapi.Store.maxNumber ≤ cell.opened
  · have : Fvapi.Store.counter cell.reads.lastCollection 1 = .error (.overflow "counter") := by
      unfold Fvapi.Store.counter
      rw [kept.count, ite_eq_right (Nat.not_lt.mpr small), ite_eq_left (by omega)]
    rw [ite_eq_left full, this]
    rfl
  · have : Fvapi.Store.counter cell.reads.lastCollection 1 = .ok (cell.opened + 1) := by
      unfold Fvapi.Store.counter
      rw [kept.count, ite_eq_right (Nat.not_lt.mpr small), ite_eq_right (by omega)]
    have named : lasting none opening bound =
        numbered bound (Fvapi.Store.fixedHex (cell.opened + 1)) := by
      show numbered bound opening.number = _
      rw [number, numeral_is]
    rw [ite_eq_right full, this, named]
    rfl

theorem place_later (held : String) (bound : BoundCollection) (position : Nat)
    (page : Fvapi.Store.Page) (now : Nat) (drawn : List String) :
    cell.reads.place limits (some held) bound position page now drawn =
      onward limits cell.reads (some held) bound position page now drawn := rfl

/-- The read state once a cursor is kept. -/
def grown (limits : Fvapi.Store.Limits) (reads : ReadState) (bound : BoundCollection)
    (next now : Nat) (handle : String) : ReadState :=
  { reads with
    cursors := reads.cursors ++ [⟨handle, bound.context, next, now + limits.cursorLifetime,
      bound.retained, bound.pinned⟩]
    collections := if reads.collections.any (fun previous =>
        previous.context.collectionId == bound.context.collectionId) then reads.collections
      else reads.collections ++ [bound] }

/-- What a hold that tells a page comes to. -/
inductive Comes (limits : Fvapi.Store.Limits) (cell : Cell) (behind : Option Told)
    (opening : Opening) (bound : BoundCollection) (reads : ReadState) (position : Nat)
    (page : Fvapi.Store.Page) (now : Nat) (drawn : List String) :
    Except RuntimeError (Option (ReadState × Value)) → Prop
  | refused {error : RuntimeError} :
      FirstOf (hindrances limits cell behind opening page now drawn) (some error) →
      Comes limits cell behind opening bound reads position page now drawn (.error error)
  | more : FirstOf (hindrances limits cell behind opening page now drawn) none →
      page.next ≠ none → (∀ handle ∈ drawn, cell.uses handle) →
      Comes limits cell behind opening bound reads position page now drawn (.ok none)
  | last : FirstOf (hindrances limits cell behind opening page now drawn) none →
      page.next = none →
      Comes limits cell behind opening bound reads position page now drawn
        (.ok (some (reads, cursorPageValue bound position page.items none)))
  | cursor {next : Nat} {handle : String} {taken rest : List String} :
      FirstOf (hindrances limits cell behind opening page now drawn) none →
      page.next = some next → drawn = taken ++ handle :: rest →
      (∀ other ∈ taken, cell.uses other) → ¬ cell.uses handle →
      Comes limits cell behind opening bound reads position page now drawn
        (.ok (some (grown limits reads bound next now handle,
          cursorPageValue bound position page.items (some handle))))

theorem hindrances_more {behind : Option Told} {opening : Opening} {page : Fvapi.Store.Page}
    {next now : Nat} {drawn : List String} (more : page.next = some next) :
    hindrances limits cell behind opening page now drawn =
      [(behind = none ∧ maxNumber ≤ cell.opened, .semantic (.overflow "collection_id")),
        (∃ told, behind = some told ∧ ¬ cell.stands told now, .semantic .invalid),
        (maxNumber < now + limits.cursorLifetime, .semantic (.overflow "cursor_expiry")),
        (limits.cursorHandles < cell.usage.cursorCount + 1, .busy "cursor_handles"),
        (limits.cursorBytes < cell.usage.cursorBytes + cursorBytes opening.query page.total,
          .busy "cursor_bytes"),
        (limits.pinnedBytes < cell.usage.pinnedBytes + viewBytes opening.root,
          .busy "pinned_bytes"),
        (8 ≤ drawn.length ∧ ∀ handle ∈ drawn, cell.uses handle,
          .semantic .collisionExhausted)] := by
  unfold hindrances
  rw [more]
  rfl

theorem hindrances_last {behind : Option Told} {opening : Opening} {page : Fvapi.Store.Page}
    {now : Nat} {drawn : List String} (last : page.next = none) :
    hindrances limits cell behind opening page now drawn =
      [(behind = none ∧ maxNumber ≤ cell.opened, .semantic (.overflow "collection_id"))] := by
  unfold hindrances
  rw [last]
  rfl

theorem placing_is (ground : Ground hash dir limits engine)
    (kept : Kept hash dir limits engine cell books marks) {query : PageQuery}
    {behind : Option Told} {opening : Opening} {bound : BoundCollection} {position : Nat}
    {page : Fvapi.Store.Page}
    (ready : Ready hash dir limits engine cell books query behind opening bound position page)
    {reads : ReadState} (cursors : reads.cursors = cell.reads.cursors)
    (usage : reads.usage = cell.reads.usage) {next : Nat} (more : page.next = some next)
    {now : Nat} {drawn : List String} (counts : ¬ (behind = none ∧ maxNumber ≤ cell.opened))
    (stood : ¬ ∃ told, behind = some told ∧ ¬ cell.stands told now) :
    Comes limits cell behind opening bound reads position page now drawn
      (placing limits reads bound position page next now drawn) := by
  have small : next ≤ Fvapi.Store.maxNumber := by
    obtain ⟨-, small, ends⟩ := chosen_ends ready.opened ground ready.chosen
    rw [more] at ends
    have small : bound.members.size ≤ Fvapi.Store.maxNumber := small
    split at ends
    · have := Option.some.inj ends
      omega
    · cases ends
  have room : reads.room limits bound next now = cell.reads.room limits bound next now := by
    unfold ReadState.room
    rw [usage, cursors]
  have refuses := hindrances_more (limits := limits) (cell := cell) (behind := behind)
    (opening := opening) (now := now) (drawn := drawn) more
  unfold placing
  rw [room, room_is kept (ready.opened.valid ground) small, ready.opened.charge,
    ready.opened.pinned, ← chosen_total ready.opened ground ready.chosen]
  by_cases expiry : Fvapi.Store.maxNumber < now + limits.cursorLifetime
  · rw [ite_eq_left expiry]
    refine .refused ?_
    rw [refuses]
    exact .inr ⟨counts, .inr ⟨stood, .inl ⟨expiry, rfl⟩⟩⟩
  rw [ite_eq_right expiry]
  by_cases one : limits.cursorHandles < cell.usage.cursorCount + 1
  · rw [ite_eq_left one]
    refine .refused ?_
    rw [refuses]
    exact .inr ⟨counts, .inr ⟨stood, .inr ⟨expiry, .inl ⟨one, rfl⟩⟩⟩⟩
  rw [ite_eq_right one]
  by_cases two : limits.cursorBytes < cell.usage.cursorBytes + cursorBytes opening.query page.total
  · rw [ite_eq_left two]
    refine .refused ?_
    rw [refuses]
    exact .inr ⟨counts, .inr ⟨stood, .inr ⟨expiry, .inr ⟨one, .inl ⟨two, rfl⟩⟩⟩⟩⟩
  rw [ite_eq_right two]
  by_cases three : limits.pinnedBytes < cell.usage.pinnedBytes + viewBytes opening.root
  · rw [ite_eq_left three]
    refine .refused ?_
    rw [refuses]
    exact .inr ⟨counts, .inr ⟨stood, .inr ⟨expiry, .inr ⟨one, .inr ⟨two, .inl ⟨three, rfl⟩⟩⟩⟩⟩⟩
  rw [ite_eq_right three]
  have chain : ∀ {told : Option RuntimeError}, FirstOf [(8 ≤ drawn.length ∧
      ∀ handle ∈ drawn, cell.uses handle, .semantic .collisionExhausted)] told →
      FirstOf (hindrances limits cell behind opening page now drawn) told := by
    intro told last
    rw [refuses]
    exact .inr ⟨counts, .inr ⟨stood, .inr ⟨expiry, .inr ⟨one, .inr ⟨two, .inr ⟨three, last⟩⟩⟩⟩⟩⟩
  have used : ∀ handle, (!reads.cursors.any (·.handle == handle)) = true ↔ ¬ cell.uses handle := by
    intro handle
    rw [cursors, ← kept.uses handle]
    simp
  dsimp only [bind, Except.bind]
  cases found : drawn.find? fun handle => !reads.cursors.any (·.handle == handle) with
  | none =>
    have all : ∀ handle ∈ drawn, cell.uses handle := fun handle inside =>
      Classical.not_not.mp fun free =>
        List.find?_eq_none.mp found handle inside ((used handle).mpr free)
    dsimp only
    by_cases few : drawn.length < 8
    · rw [ite_eq_left few]
      exact .more (chain (.inr ⟨fun many => by omega, rfl⟩)) (by rw [more]; nofun) all
    · rw [ite_eq_right few]
      exact .refused (chain (.inl ⟨⟨by omega, all⟩, rfl⟩))
  | some handle =>
    obtain ⟨hit, taken, rest, is, before⟩ := List.find?_eq_some_iff_append.mp found
    have fresh := (used handle).mp hit
    have apart : handle ∉ reads.cursors.map Fvapi.Store.Cursor.handle := by
      intro inside
      obtain ⟨cursor, there, same⟩ := List.mem_map.mp inside
      refine fresh ((kept.uses handle).mp ?_)
      rw [← cursors]
      exact List.any_eq_true.mpr ⟨cursor, there, beq_iff_eq.mpr same⟩
    have installed : reads.install limits bound next now handle =
        .ok (grown limits reads bound next now handle) := by
      unfold ReadState.install Fvapi.Store.installCursor
      rw [ite_eq_right apart]
      rfl
    dsimp only
    rw [installed]
    refine .cursor (chain (.inr ⟨fun all => fresh (all.2 handle ?_), rfl⟩)) more is ?_ fresh
    · rw [is]
      simp
    · intro other inside
      have := before other inside
      exact Classical.not_not.mp fun free => by
        rw [(used other).mpr free] at this
        cases this

/-- What a hold that tells a chosen page comes to. -/
theorem place_is (ground : Ground hash dir limits engine)
    (kept : Kept hash dir limits engine cell books marks) {query : PageQuery}
    {behind : Option Told} {opening : Opening} {bound : BoundCollection} {position : Nat}
    {page : Fvapi.Store.Page}
    (chosen : Chosen hash limits engine (Shown hash dir) cell query behind opening bound position
      page) (now : Nat) (drawn : List String) :
    Comes limits cell behind opening (lasting behind opening bound) (counted cell behind) position
      page now drawn
      (cell.reads.place limits (behind.bind Told.next) bound position page now drawn) := by
  have ready := ready_is ground kept chosen
  cases behind with
  | none =>
    rw [show (none : Option Told).bind Told.next = none from rfl,
      place_first kept (ready.first rfl)]
    by_cases full : Fvapi.Store.maxNumber ≤ cell.opened
    · rw [ite_eq_left full]
      refine .refused ?_
      unfold hindrances
      exact .inl ⟨⟨rfl, full⟩, rfl⟩
    rw [ite_eq_right full]
    have counts : ¬ ((none : Option Told) = none ∧ maxNumber ≤ cell.opened) :=
      fun all => full all.2
    unfold onward
    cases more : page.next with
    | none =>
      refine .last ?_ more
      rw [hindrances_last more]
      exact .inr ⟨counts, rfl⟩
    | some next =>
      exact placing_is ground kept ready (reads := counted cell none) rfl rfl more counts
        (by rintro ⟨_, ⟨⟩, _⟩)
  | some told =>
    obtain ⟨-, named, opens, booked⟩ := ready.later told rfl
    obtain ⟨held, named⟩ := Option.isSome_iff_exists.mp named
    rw [show (some told).bind Told.next = some held from named, place_later]
    have counts : ¬ (some told = none ∧ maxNumber ≤ cell.opened) := fun all => nomatch all.1
    unfold onward
    cases more : page.next with
    | none =>
      refine .last ?_ more
      rw [hindrances_last more]
      exact .inr ⟨counts, rfl⟩
    | some next =>
      have stands := stands_is kept named (by rw [opens]; exact booked) now
      have place : position = told.ends := ready.place
      have lost : ¬ cell.stands told now → Comes limits cell (some told) opening
          (lasting (some told) opening bound) (counted cell (some told)) position page now drawn
          (.error (.semantic .invalid)) := by
        intro gone
        refine .refused ?_
        rw [hindrances_more more]
        exact .inr ⟨counts, .inl ⟨⟨told, rfl, gone⟩, rfl⟩⟩
      dsimp only
      change Fvapi.Store.cursor cell.reads.cursors now held bound.context = _ ↔ _ at stands
      cases found : Fvapi.Store.cursor cell.reads.cursors now held bound.context with
      | invalid =>
        refine lost fun stood => ?_
        cases found.symm.trans (stands.mpr stood)
      | valid place' =>
        by_cases same : place' = position
        · dsimp only
          rw [ite_eq_right (not_not_intro same)]
          refine placing_is ground kept ready rfl rfl more counts ?_
          rintro ⟨_, ⟨⟩, no⟩
          exact no (stands.mp (by rw [found, same, place]))
        · dsimp only
          rw [ite_eq_left same]
          refine lost fun stood => same ?_
          cases found.symm.trans (stands.mpr stood)
          exact place.symm

/-! ## What is kept afterwards -/

theorem opens (kept : Kept hash dir limits engine cell books marks)
    (room : cell.opened + 1 ≤ maxNumber) {opening : Opening} {bound : BoundCollection}
    (opened : Opened hash dir limits engine opening bound)
    (number : opening.number = numeral (cell.opened + 1)) :
    Kept hash dir limits engine { cell with
      reads := { cell.reads with lastCollection := cell.opened + 1 }
      opened := cell.opened + 1 } ((opening, bound) :: books) marks := by
  refine { kept with
    count := rfl, small := room, numbers := ?_, opened := ?_, told := ?_, marked := ?_,
    resumed := ?_ }
  · show opening.number :: books.map (·.1.number) = _
    rw [kept.numbers, number, List.range'_1_concat, List.map_append, List.reverse_append,
      Nat.add_comm 1]
    rfl
  · intro book inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact opened
    · exact kept.opened book inside
  · intro page there
    obtain ⟨bound, booked, says⟩ := kept.told page there
    exact ⟨bound, List.mem_cons_of_mem _ booked, says⟩
  · intro mark inside
    obtain ⟨told, next, booked⟩ := kept.marked mark inside
    exact ⟨told, next, List.mem_cons_of_mem _ booked⟩
  · intro query behind bound position there
    obtain ⟨told, next, booked, rest⟩ := kept.resumed query behind bound position there
    exact ⟨told, next, List.mem_cons_of_mem _ booked, rest⟩

/-- A page without a cursor changes nothing but what was told. -/
theorem turns (kept : Kept hash dir limits engine cell books marks) {page : Told}
    {bound : BoundCollection} (booked : (page.opening, bound) ∈ books)
    (says : Says hash page bound) :
    Kept hash dir limits engine { cell with told := page :: cell.told } books marks := by
  refine { kept with told := ?_, marked := ?_, resumed := ?_ }
  · intro other there
    rcases List.mem_cons.mp there with rfl | there
    · exact ⟨bound, booked, says⟩
    · exact kept.told other there
  · intro mark inside
    obtain ⟨told, next, booked⟩ := kept.marked mark inside
    exact ⟨List.mem_cons_of_mem _ told, next, booked⟩
  · intro query behind bound position there
    obtain ⟨told, rest⟩ := kept.resumed query behind bound position there
    exact ⟨List.mem_cons_of_mem _ told, rest⟩

/-- A page with a cursor has it kept, its collection once. -/
theorem goes (kept : Kept hash dir limits engine cell books marks) {page : Told}
    {bound : BoundCollection} (booked : (page.opening, bound) ∈ books)
    (says : Says hash page bound) {handle : String} (named : page.next = some handle)
    (fresh : ¬ cell.uses handle) {now : Nat}
    (count : cell.usage.cursorCount + 1 ≤ limits.cursorHandles)
    (bytes : cell.usage.cursorBytes + bound.retained ≤ limits.cursorBytes)
    (pinned : cell.usage.pinnedBytes + bound.pinned ≤ limits.pinnedBytes) :
    Kept hash dir limits engine { cell with
      reads := grown limits cell.reads bound page.ends now handle
      told := page :: cell.told
      good := (page, now + limits.cursorLifetime) :: cell.good } books
      (⟨page, now + limits.cursorLifetime, bound⟩ :: marks) := by
  have turned := turns kept booked says
  have same : ∀ other ∈ cell.reads.collections,
      other.context.collectionId = bound.context.collectionId → other = bound := by
    intro other there number
    obtain ⟨mark, inside, rfl⟩ := (kept.collections other).mp there
    have booked' := (kept.marked mark inside).2.2
    refine congrArg Prod.snd (kept.unique booked' booked ?_)
    show mark.page.opening.number = page.opening.number
    rw [← (kept.opened _ booked').number, ← (kept.opened _ booked).number]
    exact number
  have any : cell.reads.collections.any (fun previous =>
      previous.context.collectionId == bound.context.collectionId) = true ↔
        bound ∈ cell.reads.collections := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨other, there, number⟩
      exact same other there (beq_iff_eq.mp number) ▸ there
    · exact fun there => ⟨bound, there, beq_self_eq_true _⟩
  have charged := says.charged (kept.opened _ booked)
  refine { turned with
    good := ?_, cursors := ?_, marked := ?_, handles := ?_, collections := ?_, once := ?_,
    fits := ?_ }
  · exact congrArg ((page, now + limits.cursorLifetime) :: ·) kept.good
  · show cell.reads.cursors ++ [_] = _
    rw [List.map_cons, List.reverse_cons, ← kept.cursors]
    simp [Mark.cursor, named]
  · intro mark inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨List.mem_cons_self, by rw [named]; rfl, booked⟩
    · exact turned.marked mark inside
  · refine List.nodup_cons.mpr ⟨fun inside => fresh ?_, kept.handles⟩
    obtain ⟨mark, inside, same⟩ := List.mem_map.mp inside
    refine ⟨(mark.page, mark.over), ?_, same.trans named⟩
    rw [kept.good]
    exact List.mem_map_of_mem (f := fun mark : Mark => (mark.page, mark.over)) inside
  · intro other
    have before := kept.collections other
    show other ∈ (if _ then _ else _) ↔ _
    by_cases there : bound ∈ cell.reads.collections
    · rw [ite_eq_left (any.mpr there), before]
      constructor
      · rintro ⟨mark, inside, is⟩
        exact ⟨mark, List.mem_cons_of_mem _ inside, is⟩
      · rintro ⟨mark, inside, is⟩
        rcases List.mem_cons.mp inside with rfl | inside
        · exact is ▸ (kept.collections bound).mp there
        · exact ⟨mark, inside, is⟩
    · rw [ite_eq_right fun yes => there (any.mp yes), List.mem_append, before]
      constructor
      · rintro (⟨mark, inside, is⟩ | is)
        · exact ⟨mark, List.mem_cons_of_mem _ inside, is⟩
        · exact ⟨_, List.mem_cons_self, (List.mem_singleton.mp is).symm⟩
      · rintro ⟨mark, inside, is⟩
        rcases List.mem_cons.mp inside with rfl | inside
        · exact .inr (List.mem_singleton.mpr is.symm)
        · exact .inl ⟨mark, inside, is⟩
  · show ((if _ then _ else _ : List BoundCollection).map _).Nodup
    by_cases there : bound ∈ cell.reads.collections
    · rw [ite_eq_left (any.mpr there)]
      exact kept.once
    · rw [ite_eq_right fun yes => there (any.mp yes), List.map_append]
      refine List.nodup_append.mpr ⟨kept.once, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, ?_⟩
      rintro number inside _ alone rfl
      obtain ⟨other, there', is⟩ := List.mem_map.mp inside
      have := List.mem_singleton.mp alone
      exact there (same other there' (is.trans this) ▸ there')
  · refine fits_is.mpr ⟨count, ?_, ?_⟩
    · rw [charged.1] at bytes
      unfold Cell.usage at bytes ⊢
      simp only [List.map_cons, List.sum_cons] at bytes ⊢
      omega
    · rw [charged.2] at pinned
      unfold Cell.usage at pinned ⊢
      simp only [List.map_cons, List.sum_cons] at pinned ⊢
      omega

theorem next_is (opening : Opening) (query : PageQuery) (position : Nat) (bound : BoundCollection)
    (place : Nat) (items : List Value) (handle : Option String) :
    Told.next ⟨opening, query, position, cursorPageValue bound place items handle⟩ = handle := by
  unfold Told.next
  rw [page_cursor]
  cases handle <;> rfl

theorem says_is {query : PageQuery} {behind : Option Told} {opening : Opening}
    {bound : BoundCollection} {position : Nat} {page : Fvapi.Store.Page}
    (ready : Ready hash dir limits engine cell books query behind opening bound position page)
    {handle : Option String} (wide : ∀ text, handle = some text → Hex 32 text)
    (more : handle.isSome = page.next.isSome) :
    Says hash ⟨opening, query, (behind.map Told.ends).getD 0,
      cursorPageValue bound position page.items handle⟩ bound where
  caller := ready.caller
  filter := ready.filter
  collection := ready.collection
  wide := by
    rw [next_is]
    exact wide
  made := by
    refine ⟨page, ?_, ?_, ?_⟩
    · rw [← ready.place]
      exact ready.chosen
    · rw [next_is]
      exact more
    · rw [next_is, ← ready.place]

/-- Its collection is among the open ones once it has its number. -/
theorem counts (kept : Kept hash dir limits engine cell books marks) {query : PageQuery}
    {behind : Option Told} {opening : Opening} {bound : BoundCollection} {position : Nat}
    {page : Fvapi.Store.Page}
    (ready : Ready hash dir limits engine cell books query behind opening bound position page)
    {drawn : List String} {now : Nat}
    (passes : FirstOf (hindrances limits cell behind opening page now drawn) none) :
    ∃ books, Kept hash dir limits engine { cell with
      reads := counted cell behind
      opened := if behind.isNone then cell.opened + 1 else cell.opened } books marks ∧
      (opening, bound) ∈ books := by
  cases behind with
  | none =>
    have room : cell.opened + 1 ≤ maxNumber := by
      unfold hindrances at passes
      rcases passes with ⟨-, bad⟩ | ⟨counts, -⟩
      · cases bad
      · have : ¬ maxNumber ≤ cell.opened := fun full => counts ⟨rfl, full⟩
        omega
    exact ⟨_, opens kept room ready.opened (ready.first rfl), List.mem_cons_self⟩
  | some told => exact ⟨books, kept, (ready.later told rfl).2.2.2⟩

theorem tells (ground : Ground hash dir limits engine)
    (kept : Kept hash dir limits engine cell books marks) {query : PageQuery}
    {behind : Option Told} {opening : Opening} {bound : BoundCollection} {position : Nat}
    {page : Fvapi.Store.Page}
    (chosen : Chosen hash limits engine (Shown hash dir) cell query behind opening bound position
      page) {now : Nat} {drawn : List String} (wide : ∀ handle ∈ drawn, Hex 32 handle)
    {reads : ReadState} {value : Value}
    (ran : cell.reads.place limits (behind.bind Told.next) bound position page now drawn =
      .ok (some (reads, value))) :
    ∃ books marks, Kept hash dir limits engine (cell.tells reads behind
      ⟨opening, query, (behind.map Told.ends).getD 0, value⟩ (now + limits.cursorLifetime))
        books marks := by
  have ready := ready_is ground kept chosen
  have outcome := place_is ground kept chosen now drawn
  rw [ran] at outcome
  cases outcome with
  | last passes more =>
    obtain ⟨books, kept, booked⟩ := counts kept ready passes
    have says := says_is ready (handle := none) nofun (by rw [more]; rfl)
    have done := turns kept booked says
    unfold Cell.tells
    rw [next_is]
    exact ⟨books, marks, done⟩
  | @cursor next handle taken rest passes more is before fresh =>
    obtain ⟨books, kept, booked⟩ := counts kept ready passes
    have says := says_is ready (handle := some handle)
      (by rintro _ ⟨⟩; exact wide handle (by rw [is]; simp)) (by rw [more]; rfl)
    have place : Told.ends ⟨opening, query, (behind.map Told.ends).getD 0,
        cursorPageValue (lasting behind opening bound) position page.items (some handle)⟩ =
          next := by
      rw [says.ends (ready.place ▸ ready.chosen)]
      show (behind.map Told.ends).getD 0 + _ = _
      rw [← ready.place]
      have ends := (chosen_ends ready.opened ground ready.chosen).2.2
      rw [more] at ends
      split at ends
      · exact (Option.some.inj ends).symm
      · cases ends
    rw [hindrances_more more] at passes
    obtain ⟨-, bad⟩ | ⟨-, passes⟩ := passes
    · cases bad
    obtain ⟨-, bad⟩ | ⟨-, passes⟩ := passes
    · cases bad
    obtain ⟨-, bad⟩ | ⟨-, passes⟩ := passes
    · cases bad
    obtain ⟨-, bad⟩ | ⟨count, passes⟩ := passes
    · cases bad
    obtain ⟨-, bad⟩ | ⟨bytes, passes⟩ := passes
    · cases bad
    obtain ⟨-, bad⟩ | ⟨pinned, -⟩ := passes
    · cases bad
    rw [chosen_total ready.opened ground ready.chosen, ← ready.opened.charge] at bytes
    rw [← ready.opened.pinned] at pinned
    have done := goes kept booked says (next_is _ _ _ _ _ _ _) fresh (now := now)
      (Nat.not_lt.mp count) (Nat.not_lt.mp bytes) (Nat.not_lt.mp pinned)
    rw [place] at done
    unfold Cell.tells
    rw [next_is]
    exact ⟨books, _, done⟩

theorem ends (ground : Ground hash dir limits engine)
    (kept : Kept hash dir limits engine cell books marks) {query : PageQuery} {behind : Told}
    {opening : Opening} {bound : BoundCollection} {position : Nat} {page : Fvapi.Store.Page}
    (chosen : Chosen hash limits engine (Shown hash dir) cell query (some behind) opening bound
      position page) (last : page.next = none) :
    ∃ books marks, Kept hash dir limits engine (cell.tells cell.reads (some behind)
      ⟨opening, query, behind.ends, cursorPageValue bound position page.items none⟩ 0)
        books marks := by
  have ready := ready_is ground kept chosen
  have says := says_is ready (handle := none) nofun (by rw [last]; rfl)
  have done := turns kept (ready.later behind rfl).2.2.2 says
  unfold Cell.tells
  rw [next_is]
  exact ⟨books, marks, done⟩

/-- Every cell that a store's readers bring about is kept so. -/
theorem all_kept (ground : Ground hash dir limits engine)
    (cells : Cells hash limits engine (Shown hash dir) cell) :
    ∃ books marks, Kept hash dir limits engine cell books marks := by
  induction cells with
  | empty => exact ⟨[], [], kept_empty⟩
  | hold _ hold earlier =>
    obtain ⟨books, marks, kept⟩ := earlier
    cases hold with
    | ages => exact ⟨books, _, kept.ages _⟩
    | views _ ran => exact ⟨books, marks, kept.views ran⟩
    | leaves => exact ⟨books, marks, kept.leaves _⟩
    | resumes good named _ ran => exact ⟨books, marks, kept.resumes good named ran⟩
    | tells chosen wide ran => exact tells ground kept chosen wide ran
    | ends chosen last => exact ends ground kept chosen last

end FvapiProof.Store.ReadTells
