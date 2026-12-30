import FvapiProof.Store.ReadCell

/-! What the readers of a store share, hold after hold (contract `docs/contracts/U4B-native.md` § 4,
O7 *Readers*): every page told belongs to a collection as its first page opened it; one cursor + one
charge for each good page, a collection as long as one of its cursors is good, nothing else. -/
namespace FvapiProof.Store.ReadKept

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreReads
open FvapiSpec.StoreModel
open Fvapi.Json (Value)
open Fvapi.Store (BoundCollection Members PageItem PageQuery ReadPin ReadState SealedRoot
  purposeOfCollection readMembers)
open FvapiSpec.StoreHistory (readable)
open FvapiProof.Store.LivePin (pinRoot)
open FvapiProof.Store.ReadCell
open FvapiProof.Store.ReadLists
open FvapiProof.Store.ReadRoot
open FvapiProof.Store.ReadTexts

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String}

/-- A good cursor: the page that told it, when its time is over, the collection that it reads. -/
structure Mark where
  page : Told
  over : Nat
  bound : BoundCollection

/-- As the store keeps it. -/
def Mark.cursor (mark : Mark) : Fvapi.Store.Cursor :=
  ⟨mark.page.next.getD "", mark.bound.context, mark.page.ends, mark.over, mark.bound.retained,
    mark.bound.pinned⟩

/-- The read cell beside the collections that were ever opened + the marks of the good pages, the
newest first. -/
structure Kept (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath)
    (limits : Fvapi.Store.Limits) (engine : String) (cell : Cell)
    (books : List (Opening × BoundCollection)) (marks : List Mark) : Prop where
  count : cell.reads.lastCollection = cell.opened
  small : cell.opened ≤ maxNumber
  numbers : books.map (·.1.number) = ((List.range' 1 cell.opened).map numeral).reverse
  opened : ∀ book ∈ books, Opened hash dir limits engine book.1 book.2
  released : cell.reads.released = []
  pins : cell.reads.pins.map (fun pin => (pin.id, pin.bytes)) =
    (cell.views.map fun view => (view.1, viewBytes view.2)).reverse
  told : ∀ page ∈ cell.told, ∃ bound, (page.opening, bound) ∈ books ∧ Says hash page bound
  good : cell.good = marks.map fun mark => (mark.page, mark.over)
  cursors : cell.reads.cursors = (marks.map Mark.cursor).reverse
  marked : ∀ mark ∈ marks, mark.page ∈ cell.told ∧ mark.page.next.isSome = true ∧
    (mark.page.opening, mark.bound) ∈ books
  handles : (marks.map (·.page.next)).Nodup
  collections : ∀ bound, bound ∈ cell.reads.collections ↔ ∃ mark ∈ marks, mark.bound = bound
  once : (cell.reads.collections.map (·.context.collectionId)).Nodup
  resumed : ∀ query behind bound position, (query, behind, bound, position) ∈ cell.resumed →
    behind ∈ cell.told ∧ behind.next.isSome = true ∧ (behind.opening, bound) ∈ books ∧
      position = behind.ends ∧ query.caller = bound.context.caller ∧
      query.filter = bound.context.filters ∧
      purposeOfCollection query.collection = some bound.context.purpose
  fits : UsageFits (toLimits limits) cell.usage {}

theorem kept_empty : Kept hash dir limits engine {} [] [] := by
  constructor
  case small => exact Nat.zero_le _
  case fits =>
    unfold Cell.usage
    simp [UsageFits]
  all_goals simp

theorem filter_sum {α : Type} (keep : α → Bool) (size : α → Nat) : ∀ xs : List α,
    ((xs.filter keep).map size).sum ≤ (xs.map size).sum
  | [] => Nat.le_refl _
  | x :: xs => by
    have rest := filter_sum keep size xs
    rw [List.filter_cons]
    split
    · simp only [List.map_cons, List.sum_cons]
      omega
    · simp only [List.map_cons, List.sum_cons]
      omega

section Facts

variable {cell : Cell} {books : List (Opening × BoundCollection)} {marks : List Mark}

/-- A number names one collection. -/
theorem Kept.unique (kept : Kept hash dir limits engine cell books marks)
    {one other : Opening × BoundCollection} (first : one ∈ books) (second : other ∈ books)
    (same : one.1.number = other.1.number) : one = other := by
  have apart : (books.map (·.1.number)).Nodup := by
    rw [kept.numbers, List.Nodup, List.pairwise_reverse]
    refine List.Pairwise.map (R := fun a b => a ≠ b ∧ a ≤ maxNumber ∧ b ≤ maxNumber) numeral
      (fun a b all same => all.1 (numeral_injective all.2.1 all.2.2 same.symm)) ?_
    refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {a b} inA inB different =>
      ⟨different, ?_, ?_⟩) List.nodup_range'
    · have := List.mem_range'_1.mp inA
      have := kept.small
      omega
    · have := List.mem_range'_1.mp inB
      have := kept.small
      omega
  exact SnapshotCollections.nodup_map_inj apart first second same

theorem Kept.says (kept : Kept hash dir limits engine cell books marks) {mark : Mark}
    (inside : mark ∈ marks) : Says hash mark.page mark.bound := by
  obtain ⟨told, -, booked⟩ := kept.marked mark inside
  obtain ⟨bound, booked', says⟩ := kept.told _ told
  cases kept.unique booked booked' rfl
  exact says

/-- What the marks of the good pages say of their charges. -/
theorem Kept.charged (kept : Kept hash dir limits engine cell books marks) {mark : Mark}
    (inside : mark ∈ marks) :
    mark.bound.retained = cursorBytes mark.page.opening.query (numberAt mark.page.value "total") ∧
      mark.bound.pinned = viewBytes mark.page.opening.root :=
  (kept.says inside).charged (kept.opened _ (kept.marked mark inside).2.2)

/-- The store's own account = the machine's. -/
theorem Kept.usage (kept : Kept hash dir limits engine cell books marks) :
    cell.reads.usage =
      ⟨0, 0, 0, cell.usage.cursorCount, cell.usage.cursorBytes, cell.usage.pinnedBytes⟩ := by
  have bytes : (cell.reads.cursors.map Fvapi.Store.Cursor.retainedBytes).sum =
      cell.usage.cursorBytes := by
    unfold Cell.usage
    rw [kept.cursors, kept.good, List.map_reverse, List.sum_reverse]
    simp only [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun mark inside => ?_)
    exact (kept.charged inside).1
  have pinned : (cell.reads.cursors.map Fvapi.Store.Cursor.pinnedBytes).sum +
      (cell.reads.pins.map ReadPin.bytes).sum = cell.usage.pinnedBytes := by
    unfold Cell.usage
    have views : cell.reads.pins.map ReadPin.bytes =
        (cell.views.map fun view => viewBytes view.2).reverse := by
      have := congrArg (List.map Prod.snd) kept.pins
      simpa only [List.map_map, List.map_reverse, Function.comp_def] using this
    rw [views, List.sum_reverse, kept.cursors, kept.good, List.map_reverse, List.sum_reverse]
    simp only [List.map_map]
    refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun mark inside => ?_))
    exact (kept.charged inside).2
  have count : cell.reads.cursors.length = cell.usage.cursorCount := by
    unfold Cell.usage
    rw [kept.cursors, kept.good]
    simp
  unfold ReadState.usage Fvapi.Store.cursorUsage
  simp only [bytes, pinned, count]

theorem fits_is : UsageFits (toLimits limits) cell.usage {} ↔
    cell.usage.cursorCount ≤ limits.cursorHandles ∧ cell.usage.cursorBytes ≤ limits.cursorBytes ∧
      cell.usage.pinnedBytes ≤ limits.pinnedBytes := by
  constructor
  · rintro ⟨-, -, -, count, bytes, pinned⟩
    exact ⟨count, bytes, pinned⟩
  · rintro ⟨count, bytes, pinned⟩
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, count, bytes, pinned⟩

/-- What a reader asks for fails for one of three reasons, in this order. -/
theorem reserve_is (count bytes pinned more moreBytes morePinned : Nat) :
    Fvapi.Store.reserve limits ⟨0, 0, 0, count, bytes, pinned⟩
        ⟨0, 0, 0, more, moreBytes, morePinned⟩ =
      if limits.cursorHandles < count + more then .error .cursorHandles
      else if limits.cursorBytes < bytes + moreBytes then .error .cursorBytes
      else if limits.pinnedBytes < pinned + morePinned then .error .pinnedBytes
      else .ok ⟨0, 0, 0, count + more, bytes + moreBytes, pinned + morePinned⟩ := by
  unfold Fvapi.Store.reserve
  simp

/-! ## The cursors -/

/-- A cursor's handle is told by one good page. -/
theorem Kept.apart (kept : Kept hash dir limits engine cell books marks) {one other : Mark}
    (first : one ∈ marks) (second : other ∈ marks) (same : one.page.next = other.page.next) :
    one = other :=
  SnapshotCollections.nodup_map_inj kept.handles first second same

theorem Kept.handle (kept : Kept hash dir limits engine cell books marks) {mark : Mark}
    (inside : mark ∈ marks) : mark.page.next = some mark.cursor.handle := by
  obtain ⟨text, is⟩ := Option.isSome_iff_exists.mp (kept.marked mark inside).2.1
  simp [Mark.cursor, is]

theorem Kept.among (kept : Kept hash dir limits engine cell books marks)
    {cursor : Fvapi.Store.Cursor} (among : cursor ∈ cell.reads.cursors) :
    ∃ mark ∈ marks, mark.cursor = cursor := by
  rw [kept.cursors] at among
  exact List.mem_map.mp (List.mem_reverse.mp among)

/-- The store finds a cursor where a good page tells it. -/
theorem Kept.finds (kept : Kept hash dir limits engine cell books marks) {mark : Mark}
    (inside : mark ∈ marks) {handle : String} (named : mark.page.next = some handle) :
    cell.reads.cursors.find? (fun cursor => cursor.handle == handle) = some mark.cursor := by
  have there : mark.cursor ∈ cell.reads.cursors := by
    rw [kept.cursors]
    exact List.mem_reverse.mpr (List.mem_map_of_mem inside)
  have hit : mark.cursor.handle = handle :=
    Option.some.inj ((kept.handle inside).symm.trans named)
  cases found : cell.reads.cursors.find? (fun cursor => cursor.handle == handle) with
  | none => exact absurd (beq_iff_eq.mpr hit) (List.find?_eq_none.mp found _ there)
  | some cursor =>
    obtain ⟨other, inside', rfl⟩ := kept.among (List.mem_of_find?_eq_some found)
    have same := List.find?_some found
    rw [beq_iff_eq] at same
    rw [kept.apart inside' inside (by rw [kept.handle inside', same, named])]

theorem Kept.misses (kept : Kept hash dir limits engine cell books marks) {handle : String}
    (missing : ∀ mark ∈ marks, mark.page.next ≠ some handle) :
    cell.reads.cursors.find? (fun cursor => cursor.handle == handle) = none := by
  refine List.find?_eq_none.mpr fun cursor among same => ?_
  obtain ⟨mark, inside, rfl⟩ := kept.among among
  exact missing mark inside (by rw [kept.handle inside, beq_iff_eq.mp same])

/-- The store keeps the collection of a good cursor under its number. -/
theorem Kept.keeps (kept : Kept hash dir limits engine cell books marks) {mark : Mark}
    (inside : mark ∈ marks) :
    cell.reads.collections.find? (fun bound =>
      bound.context.collectionId == mark.bound.context.collectionId) = some mark.bound := by
  have there := (kept.collections mark.bound).mpr ⟨mark, inside, rfl⟩
  cases found : cell.reads.collections.find? (fun bound =>
      bound.context.collectionId == mark.bound.context.collectionId) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp found _ there)
  | some bound =>
    have same := List.find?_some found
    rw [beq_iff_eq] at same
    exact congrArg some (SnapshotCollections.nodup_map_inj kept.once
      (List.mem_of_find?_eq_some found) there same)

theorem Kept.uses (kept : Kept hash dir limits engine cell books marks) (handle : String) :
    cell.reads.cursors.any (·.handle == handle) = true ↔ cell.uses handle := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨cursor, among, same⟩
    obtain ⟨mark, inside, rfl⟩ := kept.among among
    refine ⟨(mark.page, mark.over), ?_, by rw [kept.handle inside, beq_iff_eq.mp same]⟩
    rw [kept.good]
    exact List.mem_map_of_mem (f := fun mark : Mark => (mark.page, mark.over)) inside
  · rintro ⟨page, good, named⟩
    rw [kept.good] at good
    obtain ⟨mark, inside, rfl⟩ := List.mem_map.mp good
    exact ⟨mark.cursor, List.mem_of_find?_eq_some (kept.finds inside named),
      beq_iff_eq.mpr (Option.some.inj ((kept.handle inside).symm.trans named))⟩

/-- Where a cursor leads: for what its page was asked for with, as long as its time is not over. -/
theorem Kept.leads (kept : Kept hash dir limits engine cell books marks) {mark : Mark}
    (inside : mark ∈ marks) {handle : String} (named : mark.page.next = some handle)
    (caller collection : String) (filter : Value) (now : Nat) :
    (now < mark.over ∧ caller = mark.page.query.caller ∧
          collection = mark.page.query.collection ∧ filter = mark.page.query.filter) ∧
        cell.reads.resume engine handle caller collection filter none now =
          .ok (mark.bound, mark.page.ends) ∨
      ¬ (now < mark.over ∧ caller = mark.page.query.caller ∧
          collection = mark.page.query.collection ∧ filter = mark.page.query.filter) ∧
        cell.reads.resume engine handle caller collection filter none now =
          .error (.semantic .invalid) := by
  have says := kept.says inside
  have opened := kept.opened _ (kept.marked mark inside).2.2
  have keeps := kept.keeps inside
  have finds := kept.finds inside named
  unfold ReadState.resume Fvapi.Store.cursor
  cases given : purposeOfCollection collection with
  | none =>
    refine .inr ⟨?_, rfl⟩
    rintro ⟨-, -, rfl, -⟩
    cases says.collection.symm.trans given
  | some purpose =>
    have collected : collection = mark.page.query.collection ↔
        mark.bound.context.purpose = purpose := by
      constructor
      · rintro rfl
        exact Option.some.inj (says.collection.symm.trans given)
      · rintro rfl
        exact purpose_injective given says.collection
    rw [says.caller, says.filter, collected, finds]
    dsimp only [Mark.cursor] at keeps ⊢
    rw [keeps]
    have own : mark.bound.context.instanceId = engine := opened.instance'
    have equal : Fvapi.Store.ContextEqual mark.bound.context mark.bound.context :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases one : caller = mark.bound.context.caller
    · by_cases two : mark.bound.context.purpose = purpose
      · by_cases three : filter = mark.bound.context.filters
        · by_cases four : now < mark.over
          · refine .inl ⟨⟨four, one, two, three⟩, ?_⟩
            simp [own, one, two, three, four, equal]
            rfl
          · refine .inr ⟨fun all => four all.1, ?_⟩
            simp [own, one, two, three, four]
            rfl
        · refine .inr ⟨fun all => three all.2.2.2, ?_⟩
          simp [Ne.symm three]
          rfl
      · refine .inr ⟨fun all => two all.2.2.1, ?_⟩
        simp [two]
        rfl
    · refine .inr ⟨fun all => one all.2.1, ?_⟩
      simp [Ne.symm one]
      rfl

/-- A handle that no good page has leads nowhere. -/
theorem Kept.lost (kept : Kept hash dir limits engine cell books marks) {handle : String}
    (missing : ∀ mark ∈ marks, mark.page.next ≠ some handle) (caller collection : String)
    (filter : Value) (now : Nat) :
    cell.reads.resume engine handle caller collection filter none now =
      .error (.semantic .invalid) := by
  unfold ReadState.resume
  rw [kept.misses missing]
  cases purposeOfCollection collection <;> rfl

theorem Kept.marks_of (kept : Kept hash dir limits engine cell books marks) {page : Told}
    {over : Nat} (good : (page, over) ∈ cell.good) :
    ∃ mark ∈ marks, mark.page = page ∧ mark.over = over := by
  rw [kept.good] at good
  obtain ⟨mark, inside, is⟩ := List.mem_map.mp good
  cases is
  exact ⟨mark, inside, rfl, rfl⟩

theorem Kept.resumes (kept : Kept hash dir limits engine cell books marks) {query : PageQuery}
    {behind : Told} {over now : Nat} {handle : String} {bound : BoundCollection} {position : Nat}
    (good : (behind, over) ∈ cell.good) (named : behind.next = some handle)
    (ran : cell.reads.resume engine handle query.caller query.collection query.filter none now =
      .ok (bound, position)) :
    Kept hash dir limits engine
      { cell with resumed := (query, behind, bound, position) :: cell.resumed } books marks := by
  obtain ⟨mark, inside, rfl, rfl⟩ := kept.marks_of good
  rcases kept.leads inside named query.caller query.collection query.filter now with
    ⟨⟨-, caller, collection, filter⟩, led⟩ | ⟨-, no⟩
  · cases led.symm.trans ran
    have says := kept.says inside
    obtain ⟨told, some, booked⟩ := kept.marked mark inside
    refine { kept with resumed := fun query' behind' bound' position' there => ?_ }
    rcases List.mem_cons.mp there with is | there
    · cases is
      exact ⟨told, some, booked, rfl, caller.trans says.caller, filter.trans says.filter,
        by rw [collection]; exact says.collection⟩
    · exact kept.resumed query' behind' bound' position' there
  · cases no.symm.trans ran

/-! ## Holds that tell no page -/

theorem Kept.at (kept : Kept hash dir limits engine cell books marks) (now : Nat) :
    cell.reads.at now = cell.reads.expire now := by
  unfold ReadState.at
  split
  · rename_i all
    have cursors : Fvapi.Store.expireCursors now cell.reads.cursors = cell.reads.cursors :=
      List.filter_eq_self.mpr (List.all_eq_true.mp all)
    have collections : (cell.reads.expire now).collections = cell.reads.collections := by
      rw [LivePin.expire_collections, cursors]
      refine List.filter_eq_self.mpr fun bound inside => ?_
      obtain ⟨mark, there, rfl⟩ := (kept.collections bound).mp inside
      refine List.any_eq_true.mpr ⟨mark.cursor, ?_, by simp [Mark.cursor]⟩
      rw [kept.cursors]
      exact List.mem_reverse.mpr (List.mem_map_of_mem there)
    have same : cell.reads.expire now = { cell.reads with
        cursors := Fvapi.Store.expireCursors now cell.reads.cursors
        collections := (cell.reads.expire now).collections } := rfl
    rw [same, cursors, collections]
  · rfl

theorem Kept.ages (kept : Kept hash dir limits engine cell books marks) (now : Nat) :
    Kept hash dir limits engine { cell with
        reads := cell.reads.at now, good := cell.good.filter fun page => now < page.2 }
      books (marks.filter fun mark => now < mark.over) := by
  have good : (cell.good.filter fun page => now < page.2) =
      (marks.filter fun mark => now < mark.over).map fun mark => (mark.page, mark.over) := by
    rw [kept.good, List.filter_map]
    rfl
  have cursors : Fvapi.Store.expireCursors now cell.reads.cursors =
      ((marks.filter fun mark => now < mark.over).map Mark.cursor).reverse := by
    unfold Fvapi.Store.expireCursors
    rw [kept.cursors, List.filter_reverse, List.filter_map]
    rfl
  have booked : ∀ mark ∈ marks, (mark.page.opening, mark.bound) ∈ books := fun mark inside =>
    (kept.marked mark inside).2.2
  have named : ∀ mark ∈ marks, mark.bound.context.collectionId = mark.page.opening.number :=
    fun mark inside => (kept.opened _ (booked mark inside)).number
  rw [kept.at now]
  refine { kept with
    good := good, cursors := cursors, marked := ?_, handles := ?_, collections := ?_, once := ?_,
    fits := ?_ }
  · exact fun mark inside => kept.marked mark (List.mem_filter.mp inside).1
  · exact kept.handles.sublist (List.filter_sublist.map _)
  · intro bound
    show bound ∈ (cell.reads.expire now).collections ↔ _
    rw [LivePin.expire_collections, List.mem_filter, cursors, kept.collections]
    constructor
    · rintro ⟨⟨mark, inside, rfl⟩, live⟩
      obtain ⟨cursor, there, same⟩ := List.any_eq_true.mp live
      obtain ⟨other, alive, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp there)
      have inside' := (List.mem_filter.mp alive).1
      have number : other.page.opening.number = mark.page.opening.number := by
        rw [← named other inside', ← named mark inside]
        exact beq_iff_eq.mp same
      have := kept.unique (booked other inside') (booked mark inside) number
      exact ⟨other, alive, congrArg Prod.snd this⟩
    · rintro ⟨mark, alive, rfl⟩
      refine ⟨⟨mark, (List.mem_filter.mp alive).1, rfl⟩, List.any_eq_true.mpr
        ⟨mark.cursor, List.mem_reverse.mpr (List.mem_map_of_mem alive), by simp [Mark.cursor]⟩⟩
  · show ((cell.reads.expire now).collections.map _).Nodup
    rw [LivePin.expire_collections]
    exact kept.once.sublist (List.filter_sublist.map _)
  · obtain ⟨count, bytes, pinned⟩ := fits_is.mp kept.fits
    refine fits_is.mpr ⟨?_, ?_, ?_⟩
    · exact Nat.le_trans (List.length_filter_le _ _) count
    · exact Nat.le_trans (filter_sum _ _ _) bytes
    · exact Nat.le_trans (Nat.add_le_add_right (filter_sum _ _ _) _) pinned

/-- A view, exactly: refused where its name is taken, then where its bytes find no room. -/
theorem Kept.view (kept : Kept hash dir limits engine cell books marks) (root : SealedRoot)
    (number : Nat) :
    (∃ view ∈ cell.views, view.1 = numeral number) ∧
        cell.reads.view limits engine number root = .error (.semantic .invalid) ∨
      (¬ ∃ view ∈ cell.views, view.1 = numeral number) ∧
        (limits.pinnedBytes < cell.usage.pinnedBytes + viewBytes root ∧
            cell.reads.view limits engine number root = .error (.busy "pinned_bytes") ∨
          cell.usage.pinnedBytes + viewBytes root ≤ limits.pinnedBytes ∧
            cell.reads.view limits engine number root = .ok ({ cell.reads with
              pins := cell.reads.pins ++ [⟨numeral number, engine, pinRoot root, viewBytes root⟩] },
              ⟨numeral number, engine, pinRoot root, viewBytes root⟩)) := by
  obtain ⟨count, bytes, -⟩ := fits_is.mp kept.fits
  have named : Fvapi.Store.Hex 32 (numeral number) := numeral_hex number
  have taken : cell.reads.pins.any (fun pin => pin.id == numeral number) = true ↔
      ∃ view ∈ cell.views, view.1 = numeral number := by
    have ids : cell.reads.pins.map (·.id) = (cell.views.map (·.1)).reverse := by
      have := congrArg (List.map Prod.fst) kept.pins
      simpa only [List.map_map, List.map_reverse, Function.comp_def] using this
    have : (∃ pin ∈ cell.reads.pins, pin.id = numeral number) ↔
        numeral number ∈ cell.reads.pins.map (·.id) := by simp
    rw [List.any_eq_true]
    simp only [beq_iff_eq]
    rw [this, ids]
    simp
  unfold ReadState.view Fvapi.Store.bindPin
  simp only [numeral_is, named, not_true_eq_false, false_or, kept.released, List.not_mem_nil,
    taken]
  by_cases used : ∃ view ∈ cell.views, view.1 = numeral number
  · refine .inl ⟨used, ?_⟩
    simp only [used, ↓reduceIte]
    rfl
  · refine .inr ⟨used, ?_⟩
    simp only [used, ↓reduceIte]
    have room := reserve_is (limits := limits) cell.usage.cursorCount cell.usage.cursorBytes
      cell.usage.pinnedBytes 0 0 (viewBytes root)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ← kept.usage] at room
    rw [charge_is, show ({ pinnedBytes := viewBytes root } : Fvapi.Store.Usage) =
      ⟨0, 0, 0, 0, 0, viewBytes root⟩ from rfl, room]
    by_cases over : limits.pinnedBytes < cell.usage.pinnedBytes + viewBytes root
    · refine .inl ⟨over, ?_⟩
      rw [ite_eq_left over]
      rfl
    · refine .inr ⟨by omega, ?_⟩
      rw [ite_eq_right over]
      have fresh : cell.reads.pins.find? (fun pin => pin.id == numeral number) = none := by
        refine List.find?_eq_none.mpr fun pin inside same => used (taken.mp ?_)
        exact List.any_eq_true.mpr ⟨pin, inside, same⟩
      simp only [bind, Except.bind, pure, Except.pure, Fvapi.Store.readPin, List.not_mem_nil,
        ↓reduceIte, List.find?_append, fresh]
      simp
      rfl

theorem Kept.views (kept : Kept hash dir limits engine cell books marks) {root : SealedRoot}
    {number : Nat} {reads : ReadState} {pin : ReadPin}
    (ran : cell.reads.view limits engine number root = .ok (reads, pin)) :
    Kept hash dir limits engine
      { cell with reads, views := (numeral number, root) :: cell.views } books marks := by
  rcases kept.view root number with ⟨-, no⟩ | ⟨-, ⟨-, no⟩ | ⟨room, made⟩⟩
  · cases no.symm.trans ran
  · cases no.symm.trans ran
  · cases made.symm.trans ran
    refine { kept with pins := ?_, fits := ?_ }
    · simp only [List.map_append, kept.pins, List.map_cons, List.map_nil, List.reverse_cons]
    · obtain ⟨count, bytes, -⟩ := fits_is.mp kept.fits
      refine fits_is.mpr ⟨count, bytes, ?_⟩
      unfold Cell.usage at room ⊢
      simp only [List.map_cons, List.sum_cons] at room ⊢
      omega

theorem Kept.leaves (kept : Kept hash dir limits engine cell books marks) (id : String) :
    Kept hash dir limits engine { cell with
      reads := cell.reads.drop id, views := cell.views.filter fun view => view.1 ≠ id }
      books marks := by
  refine { kept with pins := ?_, fits := ?_ }
  · show ((cell.reads.pins.filter fun pin => pin.id != id).map _) = _
    have := congrArg (List.filter fun pin : String × Nat => pin.1 != id) kept.pins
    rw [List.filter_map, List.filter_reverse, List.filter_map] at this
    refine this.trans (congrArg List.reverse (congrArg _ ?_))
    refine List.filter_congr fun view _ => ?_
    show (view.1 != id) = decide (view.1 ≠ id)
    by_cases same : view.1 = id <;> simp [same]
  · obtain ⟨count, bytes, pinned⟩ := fits_is.mp kept.fits
    refine fits_is.mpr ⟨count, bytes, ?_⟩
    exact Nat.le_trans (Nat.add_le_add_left (filter_sum _ _ _) _) pinned

end Facts

end FvapiProof.Store.ReadKept
