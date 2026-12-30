import FvapiProof.StoreNative.ReadLists

/-! What the readers of a store share, hold after hold (contract `docs/contracts/U4B-native.md` § 4,
O7 *Readers*): every collection as its first page opened it, every told page a page of its
collection, one cursor + one charge for each good page. -/
namespace FvapiProof.Store.ReadCell

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreReads
open FvapiSpec.StoreModel
open Fvapi.Json (Value)
open Fvapi.Store (BoundCollection Members PageItem PageQuery ReadPin ReadState SealedRoot
  purposeOfCollection readMembers)
open FvapiSpec.StoreHistory (readable)
open FvapiProof.Store.LivePin (pinRoot)
open FvapiProof.Store.ReadLists
open FvapiProof.Store.ReadPages (listOf)
open FvapiProof.Store.ReadRoot
open FvapiProof.Store.ReadTexts

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String}

/-! ## A collection as a first page opened it -/

/-- A collection under this number. -/
def numbered (bound : BoundCollection) (number : String) : BoundCollection :=
  { bound with context := { bound.context with collectionId := number } }

theorem purpose_injective {a b : String} {purpose : Fvapi.Store.Purpose}
    (first : purposeOfCollection a = some purpose) (second : purposeOfCollection b = some purpose) :
    a = b := by
  unfold purposeOfCollection at first second
  split at first <;> cases first <;> split at second <;> cases second <;> rfl

theorem purpose_from {name : String} {purpose : Fvapi.Store.Purpose}
    (is : purposeOfCollection name = some purpose) :
    ∃ collection, collectionName collection = name ∧
      collectionPurpose collection = some (toPurpose purpose) := by
  unfold purposeOfCollection at is
  split at is <;> cases is
  · exact ⟨.catalog, rfl, rfl⟩
  · exact ⟨.rows, rfl, rfl⟩
  · exact ⟨.answers, rfl, rfl⟩
  · exact ⟨.otherMatches, rfl, rfl⟩
  · exact ⟨.keyMatches, rfl, rfl⟩
  · exact ⟨.attempts, rfl, rfl⟩

/-- What a cursor over these members keeps (C20). -/
theorem retained_is {root : SealedRoot} {data : Fvapi.Store.CandidateData} {query : PageQuery}
    {owner : Option Fvapi.Store.BlobRef} {purpose : Fvapi.Store.Purpose} {members : Members}
    (named : purposeOfCollection query.collection = some purpose)
    (found : readMembers root data query.caller query.collection query.filter owner hash =
      .ok members) :
    512 + Fvapi.Json.printSize query.filter + members.retained =
      cursorBytes query members.size := by
  have kind : members.retained = members.size *
      (if query.collection = "attempts" then 160
        else if query.collection ∈ ["other_matches", "key_matches"] then 224 else 8) := by
    obtain ⟨caller, name, filter, limit, budget⟩ := query
    dsimp only at named found ⊢
    unfold readMembers at found
    by_cases pass : ¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
        ¬ Fvapi.Store.collectionFilterValid name filter ∨ ¬ Fvapi.Store.JsonValid filter
    · rw [ite_eq_left pass] at found
      cases found
    rw [ite_eq_right pass] at found
    unfold purposeOfCollection at named
    split at named <;> cases named
    case h_1 | h_2 | h_3 =>
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at found
      dsimp only at found
      cases gone : Fvapi.Store.collectionMissingTarget root.state caller _ filter with
      | some error => rw [gone] at found; cases found
      | none =>
        rw [gone] at found
        cases found
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact Nat.mul_comm 8 _
    case h_4 | h_5 =>
      rw [ite_eq_left (by decide)] at found
      dsimp only at found
      obtain ⟨kept, -, made⟩ := TierB.bind_eq_ok found
      cases made
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      exact Nat.mul_comm 224 _
    case h_6 =>
      rw [ite_eq_right (by decide), ite_eq_left rfl] at found
      split at found
      · obtain ⟨kept, -, made⟩ := TierB.bind_eq_ok found
        cases made
        rw [ite_eq_left rfl]
        exact Nat.mul_comm 160 _
      · cases found
  unfold cursorBytes
  rw [kind, FvapiProof.Json.Size.printSize_canonical]

/-- A collection that cursors go through, over the view of the root that its first page was found
in. -/
structure Opened (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath)
    (limits : Fvapi.Store.Limits) (engine : String) (opening : Opening) (bound : BoundCollection) :
    Prop where
  shown : Shown hash dir opening.root
  wide : Hex 32 opening.number
  made : ∃ id members, bound = numbered (ReadPin.bound ⟨id, engine, pinRoot opening.root,
    viewBytes opening.root⟩ opening.query.caller bound.context.purpose opening.query.filter members
      1) opening.number
  charge : bound.retained = cursorBytes opening.query bound.members.size
  read : ∃ collection chosen items, collectionName collection = opening.query.collection ∧
    purposeOfCollection (collectionName collection) = some bound.context.purpose ∧
    (listOf bound.members).mapM (PageItem.value bound.root hash) = .ok items ∧
    SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen)
      (seen engine opening.root) (asked opening.query collection) (.ok items) ∧
    ∀ found, opening.found = some found → matching collection ∧ chosen = found

theorem page_numbered {bound : BoundCollection} {items : List Value} {collection : Collection}
    {number : String}
    (values : (listOf bound.members).mapM (PageItem.value bound.root hash) = .ok items)
    (named : purposeOfCollection (collectionName collection) = some bound.context.purpose)
    (own : Hex 32 bound.context.collectionId) (wide : Hex 32 number)
    (position limit budget : Nat) :
    (numbered bound number).page hash position limit budget =
      bound.page hash position limit budget := by
  rw [ReadPages.bound_page values, ReadPages.bound_page (bound := numbered bound number) values]
  have sizes : (fun (selected : List Value) (more : Bool) =>
      (Fvapi.Json.print (Fvapi.Store.cursorPageValue (numbered bound number) position selected
        (if more then some (String.ofList (List.replicate 32 '0')) else none))).size) =
      fun selected more => (Fvapi.Json.print (Fvapi.Store.cursorPageValue bound position selected
        (if more then some (String.ofList (List.replicate 32 '0')) else none))).size := by
    funext selected more
    have handles : ∀ text, (if more then some (String.ofList (List.replicate 32 '0'))
        else none) = some text → Hex 32 text := by
      intro text is
      cases more <;> cases is
      exact zeros_wide
    rw [print_size, print_size,
      cursor_text (bound := numbered bound number) (purpose_named named) position selected none,
      cursor_text (purpose_named named) position selected none]
    exact text_width _ _ _ _ _ _ wide own rfl handles handles
  rw [sizes]

theorem first_ran {pin : ReadPin} {query : PageQuery} {position : Nat}
    {owner : Option Fvapi.Store.BlobRef} {bound : BoundCollection} {page : Fvapi.Store.Page}
    (ran : pin.first hash query position owner = .ok (bound, page)) :
    ∃ purpose members, purposeOfCollection query.collection = some purpose ∧
      readMembers pin.root pin.root.data query.caller query.collection query.filter owner hash =
        .ok members ∧
      bound = pin.bound query.caller purpose query.filter members 1 ∧
      bound.page hash 0 query.limit query.budget = .ok page := by
  unfold ReadPin.first at ran
  cases named : purposeOfCollection query.collection with
  | none => rw [named] at ran; cases ran
  | some purpose =>
    rw [named] at ran
    dsimp only at ran
    by_cases bad : query.unfit position owner = true
    · rw [ite_eq_left bad] at ran
      cases ran
    rw [ite_eq_right bad] at ran
    obtain ⟨members, found, ran⟩ := TierB.bind_eq_ok ran
    obtain ⟨selected, chosen, ran⟩ := TierB.bind_eq_ok ran
    cases ran
    exact ⟨purpose, members, rfl, found, rfl, chosen⟩

/-- A first page opens its collection, whatever number it is told under. -/
theorem first_opens (ground : Ground hash dir limits engine) {root : SealedRoot} {pin : ReadPin}
    {query : PageQuery} {position : Nat} {owner : Option Fvapi.Store.BlobRef}
    {bound : BoundCollection} {page : Fvapi.Store.Page}
    (is : Viewed limits engine (Shown hash dir) root pin)
    (ran : pin.first hash query position owner = .ok (bound, page)) {number : String}
    (wide : Hex 32 number) :
    Opened hash dir limits engine ⟨number, root, query, none⟩ (numbered bound number) ∧
      (numbered bound number).page hash 0 query.limit query.budget = .ok page := by
  obtain ⟨shown, taken, rfl⟩ := viewed is
  have stood := stood ground shown
  obtain ⟨purpose, members, named, found, made, chosen⟩ := first_ran ran
  obtain ⟨collection, name, purposed⟩ := purpose_from named
  have named' : purposeOfCollection (collectionName collection) = some purpose := name ▸ named
  have found' : readMembers (pinRoot root) (pinRoot root).data query.caller
      (collectionName collection) query.filter owner hash = .ok members := by
    rw [name]
    exact found
  have read : ∃ chosen items, (listOf members).mapM (PageItem.value (pinRoot root) hash) =
      .ok items ∧ SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen)
        (seen engine root) (asked query collection) (.ok items) := by
    by_cases matched : matching collection
    · exact read_matched stood ground.limits matched found'
    · rcases read_own (engine := engine) stood ground.limits [] matched query.caller query.filter
          owner with ⟨cause, -, gone⟩ | ⟨members', items, there, values, read⟩
      · cases gone.symm.trans found'
      · cases there.symm.trans found'
        exact ⟨[], items, values, read⟩
  obtain ⟨matches', items, values, read⟩ := read
  have own : Hex 32 bound.context.collectionId := by
    rw [made, ReadPin.bound, numeral_is]
    exact numeral_hex 1
  have purposeIs : bound.context.purpose = purpose := by
    rw [made]
    rfl
  have values : (listOf bound.members).mapM (PageItem.value bound.root hash) = .ok items := by
    rw [made]
    exact values
  rw [← purposeIs] at named'
  refine ⟨⟨shown, wide, ⟨Fvapi.Store.fixedHex taken, members, ?_⟩, ?_, collection, matches', items,
    name, named', values, read, nofun⟩, ?_⟩
  · show numbered bound number = numbered (ReadPin.bound _ _ bound.context.purpose _ _ _) number
    rw [purposeIs, ← made]
  · rw [made]
    exact retained_is named found
  · exact (page_numbered values named' own wide 0 query.limit query.budget).trans chosen

theorem matched_ran {pin : ReadPin} {query : PageQuery} {list : List Fvapi.Store.EntryId}
    {bound : BoundCollection} {page : Fvapi.Store.Page}
    (ran : pin.matched hash query list = .ok (bound, page)) :
    ∃ purpose, purposeOfCollection query.collection = some purpose ∧
      bound = pin.bound query.caller purpose query.filter (.matched list.toArray) 1 ∧
      bound.page hash 0 query.limit query.budget = .ok page := by
  unfold ReadPin.matched at ran
  cases named : purposeOfCollection query.collection with
  | none => rw [named] at ran; cases ran
  | some purpose =>
    rw [named] at ran
    dsimp only at ran
    obtain ⟨page', is, ran⟩ := TierB.bind_eq_ok ran
    cases ran
    exact ⟨purpose, rfl, rfl, is⟩

/-- The items of a list of matches that a lookup has found. -/
theorem found_items {chosen : List EntryId} {collection : Collection}
    {snapshot : SnapshotData} {items : List Value} {query : PageQuery}
    (matched : matching collection)
    (read : SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen)
      snapshot (asked query collection) (.ok items)) :
    items = chosen.map entryValue := by
  cases read with
  | ok _ _ denotes =>
    simp only [matching, List.mem_cons, List.not_mem_nil, or_false] at matched
    obtain ⟨-, denotes⟩ := denotes
    rcases matched with rfl | rfl
    all_goals
      obtain ⟨members, is, -, -, items⟩ := denotes
      rw [items, show members = _ from is]

/-- So does the first page of such a list. -/
theorem found_opens (ground : Ground hash dir limits engine) {root : SealedRoot} {pin : ReadPin}
    {query : PageQuery} {list : List Fvapi.Store.EntryId} {collection : Collection}
    {snapshot : SnapshotData} {items : List Value} {bound : BoundCollection}
    {page : Fvapi.Store.Page} (is : Viewed limits engine (Shown hash dir) root pin)
    (matched : matching collection) (name : collectionName collection = query.collection)
    (same : Seen engine root snapshot)
    (read : SnapshotRead (Convert.hash hash) (readable limits) (ownOrder (list.map toEntryId))
      snapshot (asked query collection) (.ok items))
    (ran : pin.matched hash query list = .ok (bound, page)) {number : String}
    (wide : Hex 32 number) :
    Opened hash dir limits engine ⟨number, root, query, some (list.map toEntryId)⟩
        (numbered bound number) ∧
      (numbered bound number).page hash 0 query.limit query.budget = .ok page := by
  obtain ⟨shown, taken, rfl⟩ := viewed is
  obtain ⟨purpose, named, made, chosen⟩ := matched_ran ran
  obtain rfl : snapshot = seen engine root := by
    obtain ⟨id, state, reference, address, world⟩ := same
    cases snapshot
    subst id state reference address world
    rfl
  have items_are := found_items matched read
  have own : Hex 32 bound.context.collectionId := by
    rw [made, ReadPin.bound, numeral_is]
    exact numeral_hex 1
  have purposeIs : bound.context.purpose = purpose := by
    rw [made]
    rfl
  have named' : purposeOfCollection (collectionName collection) = some bound.context.purpose := by
    rw [purposeIs, name]
    exact named
  have values : (listOf bound.members).mapM (PageItem.value bound.root hash) = .ok items := by
    rw [made, items_are, List.map_map]
    exact Matches.matched_items _ _ _
  refine ⟨⟨shown, wide, ⟨Fvapi.Store.fixedHex taken, .matched list.toArray, ?_⟩, ?_, collection, _,
    items, name, named', values, read, fun _ given => ⟨matched, Option.some.inj given⟩⟩, ?_⟩
  · show numbered bound number = numbered (ReadPin.bound _ _ bound.context.purpose _ _ _) number
    rw [purposeIs, ← made]
  · rw [made]
    show 512 + Fvapi.Json.printSize query.filter + 224 * list.toArray.size = _
    unfold cursorBytes
    rw [FvapiProof.Json.Size.printSize_canonical, Nat.mul_comm 224]
    simp only [matching, List.mem_cons, List.not_mem_nil, or_false] at matched
    rcases matched with rfl | rfl <;> simp [← name, collectionName, ReadPin.bound, numbered,
      Members.size]
  · exact (page_numbered values named' own wide 0 query.limit query.budget).trans chosen

section Facts

variable {opening : Opening} {bound : BoundCollection}

theorem Opened.root (is : Opened hash dir limits engine opening bound) :
    bound.root = pinRoot opening.root := by
  obtain ⟨id, members, made⟩ := is.made
  rw [made]
  rfl

theorem Opened.number (is : Opened hash dir limits engine opening bound) :
    bound.context.collectionId = opening.number := by
  obtain ⟨id, members, made⟩ := is.made
  rw [made]
  rfl

theorem Opened.caller (is : Opened hash dir limits engine opening bound) :
    bound.context.caller = opening.query.caller := by
  obtain ⟨id, members, made⟩ := is.made
  rw [made]
  rfl

theorem Opened.filters (is : Opened hash dir limits engine opening bound) :
    bound.context.filters = opening.query.filter := by
  obtain ⟨id, members, made⟩ := is.made
  rw [made]
  rfl

theorem Opened.instance' (is : Opened hash dir limits engine opening bound) :
    bound.context.instanceId = engine := by
  obtain ⟨id, members, made⟩ := is.made
  rw [made]
  rfl

theorem Opened.pinned (is : Opened hash dir limits engine opening bound) :
    bound.pinned = viewBytes opening.root := by
  obtain ⟨id, members, made⟩ := is.made
  rw [made]
  rfl

theorem Opened.purpose (is : Opened hash dir limits engine opening bound) :
    purposeOfCollection opening.query.collection = some bound.context.purpose := by
  obtain ⟨collection, _, _, name, named, -⟩ := is.read
  rw [← name]
  exact named

/-- Its cursors' context passes the store's own check. -/
theorem Opened.valid (is : Opened hash dir limits engine opening bound)
    (ground : Ground hash dir limits engine) : bound.context.Valid := by
  have means := represented (limits := limits) (stood ground is.shown) ground.limits
  have rooted : (RecordRef.erase (⟨toDigest opening.root.reference.digest,
      opening.root.reference.bytes⟩ : RecordRef .generation)).Valid := by
    obtain ⟨closure, -, all, held, -⟩ := means.2.2.2.2.1
    exact (held _ ((all _).mpr (.root List.mem_cons_self))).1
  refine (Snapshot.cursorContextValidExact _).mpr ?_
  obtain ⟨collection, chosen, items, name, named, -, read, -⟩ := is.read
  have fits : (asked opening.query collection).Valid := by
    cases read with
    | ok _ _ denotes => exact denotes.1
  obtain ⟨id, members, made⟩ := is.made
  rw [made]
  generalize bound.context.purpose = purpose at named
  obtain ⟨token, schema, json, keys, key⟩ := fits
  refine ⟨means.2.1.1.1, ground.engine, is.wide, means.2.1.1.2.1, rooted, token, rfl, ?_, json,
    ?_, ?_⟩
  · exact (Snapshot.purposeRouteExact purpose).symm
  · cases collection <;> cases named <;> exact schema
  · cases collection <;> cases named
    case otherMatches.refl => exact ⟨keys (by simp [asked]), rfl⟩
    case keyMatches.refl => exact ⟨keys (by simp [asked]), key rfl, rfl⟩
    all_goals rfl

/-- All positions in it are numbers. -/
theorem Opened.length (is : Opened hash dir limits engine opening bound)
    (ground : Ground hash dir limits engine) {items : List Value}
    (values : (listOf bound.members).mapM (PageItem.value bound.root hash) = .ok items) :
    bound.members.size = items.length ∧ items.length ≤ maxNumber := by
  refine ⟨by rw [ReadPages.size_eq, (ReadPages.mapM_at values).1], ?_⟩
  have means := represented (limits := limits) (stood ground is.shown) ground.limits
  obtain ⟨collection, chosen, items', name, named, values', read, -⟩ := is.read
  cases values.symm.trans values'
  cases read with
  | ok _ _ denotes =>
    refine Snapshot.pinnableCollectionLength means.2.1.1 denotes ?_
    have := congrArg Option.isSome named
    rwa [purpose_is, Option.isSome_map] at this

end Facts

/-! ## A page told -/

theorem object_member (fields : List (String × Value)) (name : String) :
    member (Value.object fields) name = (fields.find? fun field => field.1 == name).map Prod.snd :=
  StartupProject.member_object fields name

theorem page_items (bound : BoundCollection) (position : Nat) (items : List Value)
    (handle : Option String) :
    arrayAt (Fvapi.Store.cursorPageValue bound position items handle) "items" = items := by
  unfold arrayAt Fvapi.Store.cursorPageValue
  rw [object_member, List.find?_append]
  simp

theorem text_items (state : State) (query : Query) (engine number : String) (position : Nat)
    (page : Page) (handle : Option String) :
    arrayAt (cursorText state query engine number position page handle) "items" = page.items := by
  unfold arrayAt cursorText heading
  rw [show (jsonObject : List (String × Value) → Value) = Value.object from rfl, object_member,
    List.find?_append]
  simp

theorem page_total (bound : BoundCollection) (position : Nat) (items : List Value)
    (handle : Option String) :
    numberAt (Fvapi.Store.cursorPageValue bound position items handle) "total" =
      bound.members.size := by
  unfold numberAt Fvapi.Store.cursorPageValue
  rw [object_member, List.find?_append]
  simp

theorem page_cursor (bound : BoundCollection) (position : Nat) (items : List Value)
    (handle : Option String) :
    member (Fvapi.Store.cursorPageValue bound position items handle) "next_cursor" =
      handle.map .str := by
  unfold Fvapi.Store.cursorPageValue
  rw [object_member, List.find?_append]
  cases handle <;> simp [Fvapi.Store.optionalValue]

/-- A page that was told = the page of its collection at its place, in the store's words. -/
structure Says (hash : Fvapi.Store.Hash) (page : Told) (bound : BoundCollection) : Prop where
  caller : page.query.caller = bound.context.caller
  filter : page.query.filter = bound.context.filters
  collection : purposeOfCollection page.query.collection = some bound.context.purpose
  wide : ∀ handle, page.next = some handle → Hex 32 handle
  made : ∃ selected, bound.page hash page.position page.query.limit page.query.budget =
      .ok selected ∧ page.next.isSome = selected.next.isSome ∧
    page.value = Fvapi.Store.cursorPageValue bound page.position selected.items page.next

section Told

variable {opening : Opening} {bound : BoundCollection}

/-- The page that the store chooses is the reviewed one. -/
theorem Opened.chosen (is : Opened hash dir limits engine opening bound)
    {collection : Collection} {items : List Value}
    (name : collectionName collection = opening.query.collection)
    (values : (listOf bound.members).mapM (PageItem.value bound.root hash) = .ok items)
    {position limit budget : Nat} {page : Fvapi.Store.Page}
    (chosen : bound.page hash position limit budget = .ok page) :
    FvapiSpec.Store.PageExact items position limit budget
      (cursorSize (toState opening.root.state) (asked opening.query collection) engine
        opening.number position items.length) (toPage page) := by
  have named : purposeOfCollection (collectionName collection) = some bound.context.purpose :=
    name ▸ is.purpose
  have own : Hex 32 bound.context.collectionId := is.number ▸ is.wide
  rcases bound_told values named own is.wide position limit budget with ⟨-, bad⟩ |
    ⟨page', made, -, exact⟩
  · cases bad.symm.trans chosen
  · cases made.symm.trans chosen
    rw [is.root, is.caller, is.filters, is.instance'] at exact
    exact exact

/-- Where a page ends the next one begins. -/
theorem chosen_ends (is : Opened hash dir limits engine opening bound)
    (ground : Ground hash dir limits engine) {position limit budget : Nat}
    {page : Fvapi.Store.Page} (chosen : bound.page hash position limit budget = .ok page) :
    position + page.items.length ≤ bound.members.size ∧ bound.members.size ≤ maxNumber ∧
      page.next = if position + page.items.length < bound.members.size then
        some (position + page.items.length) else none := by
  obtain ⟨collection, _, items, name, -, values, -⟩ := is.read
  obtain ⟨total, small⟩ := is.length ground values
  have exact := is.chosen name values chosen
  obtain ⟨-, -, -, inside, -, -, -, fits, next, -⟩ := exact
  rw [List.length_drop] at fits next
  dsimp only [toPage] at fits next
  rw [total]
  refine ⟨by omega, small, next.trans ?_⟩
  by_cases more : page.items.length < items.length - position
  · have : position + page.items.length < items.length := by omega
    simp only [more, this, ↓reduceIte]
  · have : ¬ position + page.items.length < items.length := by omega
    simp only [more, this, ↓reduceIte]

theorem chosen_total (is : Opened hash dir limits engine opening bound)
    (ground : Ground hash dir limits engine) {position limit budget : Nat}
    {page : Fvapi.Store.Page} (chosen : bound.page hash position limit budget = .ok page) :
    page.total = bound.members.size := by
  obtain ⟨collection, _, items, name, -, values, -⟩ := is.read
  rw [(is.length ground values).1]
  exact (is.chosen name values chosen).2.2.2.2.1

/-- What its cursor keeps. -/
theorem Says.charged {page : Told} (says : Says hash page bound)
    (opened : Opened hash dir limits engine page.opening bound) :
    bound.retained = cursorBytes page.opening.query (numberAt page.value "total") ∧
      bound.pinned = viewBytes page.opening.root := by
  obtain ⟨selected, -, -, value⟩ := says.made
  exact ⟨by rw [value, page_total]; exact opened.charge, opened.pinned⟩

theorem Says.ends {page : Told} (says : Says hash page bound) {selected : Fvapi.Store.Page}
    (chosen : bound.page hash page.position page.query.limit page.query.budget = .ok selected) :
    page.ends = page.position + selected.items.length := by
  obtain ⟨selected', made, -, value⟩ := says.made
  cases made.symm.trans chosen
  unfold Told.ends
  rw [value, page_items]

end Told

end FvapiProof.Store.ReadCell
