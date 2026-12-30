import FvapiProof.Lookup.Plan
import FvapiProof.Lookup.Ranked
import FvapiProof.Lookup.Sizes
import FvapiProof.Lookup.Unique
import FvapiProof.Store.ReadCell

/-! The lists that go with an answer (contract `docs/contracts/U5-lookup.md` L3, L8): each one is a
collection that V12 lets its pages be read from; its first page is cut by count alone. -/
namespace FvapiProof.Lookup.Lists

open Fvapi.Json (Value printSize listSize)
open Fvapi.Store (BoundCollection PageQuery ReadPin SealedRoot)
open FvapiSpec.Lookup FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreReads
open FvapiSpec.StoreModel (toKeys toEntryId toState toPage)
open FvapiProof.Json.Size (printSize_arr printSize_canonical)
open FvapiProof.Lookup.Forms
open FvapiProof.Lookup.Sizes
open FvapiProof.Store

/-! ## The entries of a list -/

theorem entry_at {state : State} (valid : state.Valid) {entry : Entry}
    (inside : entry ∈ state.entries) : entryAt state entry.identity = some entry := by
  unfold entryAt
  cases found : state.entries.find? fun other => other.identity == entry.identity with
  | none => simpa using List.find?_eq_none.mp found entry inside
  | some other =>
    have same : other.identity = entry.identity :=
      eq_of_beq (List.find?_some (p := fun other : Entry => other.identity == entry.identity) found)
    rw [Record.once_same valid.2.2.2.2.2.2.2.2.1 (List.mem_of_find?_eq_some found) inside same]

/-- Each one is there once + on record. -/
theorem ranked_known {state : State} (valid : state.Valid) {keys : Keys} {found : List EntryId}
    (ranked : Ranked state keys found) : found.Nodup ∧ ∀ identity ∈ found,
      entryIdValid identity ∧ ∃ entry, entryAt state identity = some entry := by
  obtain ⟨entries, rfl, members, sorted⟩ := ranked
  refine ⟨List.pairwise_map.mpr (sorted.imp_of_mem fun {a b} one two before same => ?_),
    fun identity inside => ?_⟩
  · have there := ((members a).mp one).1
    have there' := ((members b).mp two).1
    obtain rfl := Record.once_same valid.2.2.2.2.2.2.2.2.1 there there' same
    exact before_asymm before before
  · obtain ⟨entry, among, rfl⟩ := List.mem_map.mp inside
    have there := ((members entry).mp among).1
    exact ⟨(valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 entry there).1, entry, entry_at valid there⟩

/-! ## A page cut by count -/

/-- Where a page of as many as the limit lets through fits, the limit alone cuts. -/
theorem cut_by_count {items : List Value} {position limit budget : Nat}
    {size : List Value → Bool → Nat} {page : Page}
    (exact : PageExact items position limit budget size page)
    (small : ∀ m more, m ≤ limit → size ((items.drop position).take m) more ≤ budget) :
    page.items = (items.drop position).take limit := by
  obtain ⟨some', -, -, -, -, is, few, fits, -, -, whole⟩ := exact
  by_cases empty : items.drop position = []
  · rw [is, empty, List.take_nil, List.take_nil]
  · obtain ⟨-, whole⟩ := whole empty
    rw [ite_eq_right (Nat.not_lt.mpr (small 1 _ some'))] at whole
    by_cases more : page.items.length < limit ∧ page.items.length < (items.drop position).length
    · have next := small (page.items.length + 1)
        (decide (page.items.length + 1 < (items.drop position).length)) (by omega)
      have long := whole.2 (page.items.length + 1) (by omega) (by omega) (by omega)
      omega
    · rw [is]
      by_cases all : page.items.length = limit
      · rw [all]
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-! ## The text of a page -/

theorem summary_size {state : State} (valid : state.Valid) :
    printSize (summary state) ≤ 342 := by
  have counts : ∀ {name : String} {n : Nat}, (name, n) ∈ counterPairs state →
      printSize (.int n) ≤ 16 := fun inside => number_size (valid.2.2.2.2.1 _ inside)
  have store := hex_size valid.1
  have generation := number_size valid.2.1
  have operation := counts (List.mem_of_getElem? (i := 0) rfl)
  have request := counts (List.mem_of_getElem? (i := 1) rfl)
  have answer := counts (List.mem_of_getElem? (i := 2) rfl)
  have change := counts (List.mem_of_getElem? (i := 3) rfl)
  have catalog := counts (List.mem_of_getElem? (i := 4) rfl)
  refine Nat.le_trans (object_size ["store_id", "generation", "last_operation", "last_request",
    "last_answer", "last_change_seq", "catalog_revision"] rfl (by decide)) ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  omega

/-- Beside its items a page tells no more than this, whichever collection it is of. -/
theorem page_size {state : State} (valid : state.Valid) {query : Query} {engine number : String}
    (named : Hex 32 engine) (wide : Hex 32 number)
    (caller : ScalarDenotes .token (.str query.caller)) {n : Nat}
    (filters : printSize query.filters ≤ n) {position total : Nat} (place : position ≤ maxNumber)
    (count : total ≤ maxNumber) (items : List Value) (more : Bool) :
    cursorSize state query engine number position total items more ≤
      1000 + n + listSize items := by
  unfold cursorSize
  rw [← printSize_canonical]
  have state := summary_size valid
  have name : printSize (.str (collectionName query.collection)) ≤ 17 := by
    rw [printSize_canonical]
    cases query.collection <;> decide
  have caller := token_size caller
  have engine := hex_size named
  have number := hex_size wide
  have cursor := hex_size ReadLists.zeros_wide
  have total := number_size count
  have place := number_size place
  have list : printSize (.arr items) = listSize items + 2 := printSize_arr items
  cases more with
  | false =>
    refine Nat.le_trans (object_size ["snapshot", "collection", "caller", "filter", "instance_id",
      "collection_id", "position", "total", "items"] rfl (by decide)) ?_
    simp only [Bool.false_eq_true, ↓reduceIte, heading, optionalValue, Option.toList_none,
      List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega
  | true =>
    refine Nat.le_trans (object_size ["snapshot", "collection", "caller", "filter", "instance_id",
      "collection_id", "position", "total", "items", "next_cursor"] rfl (by decide)) ?_
    simp only [↓reduceIte, heading, optionalValue, Option.toList_some, List.map_nil,
      List.cons_append, List.nil_append, List.map_cons, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]
    omega

/-! ## What a list is asked for with -/

theorem keys_there (keys : Keys) : member (keysValue keys) "spec_id" = keys.spec.map .str ∧
    member (keysValue keys) "artifact_sha256" = keys.artifact.map .str ∧
    member (keysValue keys) "statement_digest" = keys.statement.map .str := by
  obtain ⟨spec, artifact, statement⟩ := keys
  refine ⟨?_, ?_, ?_⟩ <;> rw [keysValue, at_json] <;>
    cases spec <;> cases artifact <;> cases statement <;> rfl

theorem keys_nonempty {keys : Keys} (some' : keys.Nonempty) : KeysNonempty (keysValue keys) := by
  obtain ⟨spec, artifact, statement⟩ := keys_there keys
  unfold KeysNonempty present
  rw [spec, artifact, statement]
  obtain ⟨_ | _, _ | _, _ | _⟩ := keys <;> simp [Keys.Nonempty] at some' ⊢

variable {ask : Fvapi.Lookup.Ask}

theorem others_valid (proper : Proper ask) {hit : EntryId} (named : entryIdValid hit) :
    Query.Valid ⟨.otherMatches, caller ask,
      jsonObject [("keys", keysValue (toKeys ask.keys)), ("hit", entryValue hit)]⟩ := by
  refine ⟨Record.token_kept (Record.sent proper.context.1).caller, ?_, ?_, fun _ => ?_, nofun⟩
  · exact object_denotes ["keys", "hit"] ["keys", "hit"] rfl rfl (by decide) (by decide) <|
      with_field ((at_name _ _).trans rfl) (Record.keys_denotes proper.keys) <|
      with_field ((at_name _ _).trans rfl) (Record.entry_denotes named) trivial
  · refine fits_valid.mp (object_fits ["keys", "hit"] rfl (by decide) (by decide)
      fun given inside => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact keys_fits proper.keys
    · exact Record.entry_fits named
  · dsimp only
    rw [field, at_json]
    exact keys_nonempty proper.nonempty

theorem matches_valid (proper : Proper ask) {name : String}
    (among : name ∈ ["spec_id", "artifact_sha256", "statement_digest"])
    (there : present (keysValue (toKeys ask.keys)) name) :
    Query.Valid ⟨.keyMatches, caller ask,
      jsonObject [("keys", keysValue (toKeys ask.keys)), ("key_name", .str name)]⟩ := by
  have named : Denotes (enumeration ["spec_id", "artifact_sha256", "statement_digest"])
      (.str name) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  refine ⟨Record.token_kept (Record.sent proper.context.1).caller, ?_, ?_, fun _ => ?_,
    fun _ => ?_⟩
  · exact object_denotes ["keys", "key_name"] ["keys", "key_name"] rfl rfl (by decide)
      (by decide) <|
      with_field ((at_name _ _).trans rfl) (Record.keys_denotes proper.keys) <|
      with_field ((at_name _ _).trans rfl) named trivial
  · refine fits_valid.mp (object_fits ["keys", "key_name"] rfl (by decide) (by decide)
      fun given inside => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside among
    rcases inside with rfl | rfl
    · exact keys_fits proper.keys
    · exact fits_str (by rcases among with rfl | rfl | rfl <;> decide)
  · dsimp only
    rw [field, at_json]
    exact keys_nonempty proper.nonempty
  · dsimp only
    rw [field, at_json, textAt, at_json]
    exact there

/-- The keys one by one, as the reviewed text has them. -/
theorem each_single (keys : Fvapi.Store.Keys) : each (toKeys keys) =
    (Fvapi.Lookup.single keys).map fun (name, key, alone) => (name, key, toKeys alone) := by
  obtain ⟨spec, artifact, statement⟩ := keys
  cases spec <;> cases artifact <;> cases statement <;> rfl

theorem single_facts {keys : Fvapi.Store.Keys} {given : String × String × Fvapi.Store.Keys}
    (inside : given ∈ Fvapi.Lookup.single keys) :
    given.1 ∈ ["spec_id", "artifact_sha256", "statement_digest"] ∧
      present (keysValue (toKeys keys)) given.1 ∧ (toKeys given.2.2).Nonempty := by
  obtain ⟨spec, artifact, statement⟩ := keys_there (toKeys keys)
  unfold Fvapi.Lookup.single at inside
  simp only [List.mem_append, List.mem_map, Option.mem_toList] at inside
  rcases inside with (⟨key, is, rfl⟩ | ⟨key, is, rfl⟩) | ⟨key, is, rfl⟩
  · refine ⟨by simp, ?_, nofun⟩
    unfold present
    rw [spec, show (toKeys keys).spec = some key from is]
    rfl
  · refine ⟨by simp, ?_, nofun⟩
    unfold present
    rw [artifact, show (toKeys keys).artifact = some key from is]
    rfl
  · refine ⟨by simp, ?_, nofun⟩
    unfold present
    rw [statement, show (toKeys keys).statement = some key from is]
    rfl

/-! ## The list as the store has it -/

section Listed

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String} {root : SealedRoot} {pin : ReadPin}

/-- V12 lets the collection be the list; its first page holds as many of its entries as are asked
for. -/
theorem listed (ground : Ground hash dir limits engine)
    (is : Viewed limits engine (Shown hash dir) root pin) {collection : Collection}
    (matched : matching collection) {query : PageQuery}
    (name : collectionName collection = query.collection) {list : List Fvapi.Store.EntryId}
    (valid : (asked query collection).Valid)
    (there : missingTarget (toState root.state) (asked query collection) = none)
    (once : (list.map toEntryId).Nodup)
    (known : ∀ identity ∈ list.map toEntryId, entryIdValid identity ∧
      ∃ entry, entryAt (toState root.state) identity = some entry)
    (small : printSize query.filter ≤ 641) (budget : query.budget = 262144)
    {made : BoundCollection × Fvapi.Store.Page} (ran : pin.matched hash query list = .ok made) :
    (∀ cell, Chosen hash limits engine (Shown hash dir) cell query none
      ⟨numeral (cell.opened + 1), root, query, some (list.map toEntryId)⟩ made.1 0 made.2) ∧
    made.2.total = list.length ∧
    made.2.items = ((list.map toEntryId).take query.limit).map entryValue := by
  obtain ⟨bound, page⟩ := made
  have rep := ReadRoot.represented (ReadRoot.stood ground is.1) ground.limits
  have read : SnapshotRead (Convert.hash hash) (FvapiSpec.StoreHistory.readable limits)
      (ownOrder (list.map toEntryId)) (ReadLists.seen engine root) (asked query collection)
        (.ok ((list.map toEntryId).map entryValue)) := by
    refine .ok rep there ⟨valid, ?_⟩
    have two : collection = .otherMatches ∨ collection = .keyMatches := by
      simpa only [matching, List.mem_cons, List.not_mem_nil, or_false] using matched
    rcases two with rfl | rfl
    · exact ⟨_, (ite_eq_left rfl).mpr rfl, once, fun identity inside => (known identity inside).2,
        rfl⟩
    · exact ⟨_, (ite_eq_right nofun).mpr rfl, once,
        fun identity inside => (known identity inside).2, rfl⟩
  obtain ⟨opened, chosen⟩ := ReadCell.found_opens ground is matched name ReadLists.seen_is read ran
    (ReadTexts.numeral_hex 1)
  obtain ⟨purpose, -, made, -⟩ := ReadCell.matched_ran ran
  have values : (ReadPages.listOf (ReadCell.numbered bound (numeral 1)).members).mapM
      (Fvapi.Store.PageItem.value (ReadCell.numbered bound (numeral 1)).root hash) =
        .ok ((list.map toEntryId).map entryValue) := by
    rw [made]
    refine (Matches.matched_items _ _ _).trans ?_
    rw [List.map_map]
    rfl
  have exact := opened.chosen name values chosen
  have length := (opened.length ground values).2
  have total : page.total = ((list.map toEntryId).map entryValue).length := exact.2.2.2.2.1
  refine ⟨fun cell => .found is matched name ReadLists.seen_is read ran, ?_, ?_⟩
  · rw [total, List.length_map, List.length_map]
  · refine (cut_by_count (page := toPage page) exact fun m more few => ?_).trans List.map_take.symm
    refine Nat.le_trans (page_size rep.2.1.1 ground.engine (ReadTexts.numeral_hex 1) valid.1 small
      (Nat.zero_le _) length _ _) ?_
    rw [List.drop_zero, ← List.map_take]
    have size := entries_size (list := (list.map toEntryId).take m) fun identity inside =>
      (known identity (List.mem_of_mem_take inside)).1
    have short := List.length_take_le m (list.map toEntryId)
    have most := exact.2.1
    rw [budget]
    omega

end Listed

/-! ## A plan's lists -/

theorem mapM_related {α β ε : Type} {read : α → Except ε β} {relation : α → β → Prop} :
    ∀ {items : List α} {values : List β}, items.mapM read = .ok values →
      (∀ item ∈ items, ∀ value, read item = .ok value → relation item value) →
      RelatedLists relation items values
  | [], _, ran, _ => by
    cases ran
    trivial
  | item :: rest, _, ran, each => by
    rw [List.mapM_cons] at ran
    obtain ⟨value, here, ran⟩ := TierB.bind_eq_ok ran
    obtain ⟨others, after, ran⟩ := TierB.bind_eq_ok ran
    cases ran
    exact ⟨each item (List.mem_cons_self ..) value here,
      mapM_related after fun other inside => each other (List.mem_cons_of_mem _ inside)⟩

theorem filters_size (proper : Proper ask) {name : String} {value : Value}
    (short : (FvapiSpec.Json.strText name).length ≤ 28) (small : printSize value ≤ 208) :
    printSize (jsonObject [("keys", keysValue (toKeys ask.keys)), (name, value)]) ≤ 641 := by
  have keys := keys_size proper.keys
  refine Nat.le_trans (object_size ["keys", name] rfl fun other inside => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · decide
    · exact short
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil]
    omega

/-- A plan asks for a list as the reviewed text does. -/
theorem query_is (collection : Collection) (more : String × Value) (found : List EntryId)
    (first : Nat) : queryOf ask (collectionName collection) more first =
      (Listing.mk collection (jsonObject [("keys", keysValue (toKeys ask.keys)), more]) found
        first).query (caller ask) := by
  unfold queryOf Listing.query caller
  rw [FvapiProof.Store.Formats.text_equal, FvapiProof.Store.Formats.field_equal]
  rfl

theorem hit_there {state : State} {keys : Value} {asker : String} {hit : Fvapi.Store.EntryId}
    (held : ∃ entry, entryAt state (toEntryId hit) = some entry) :
    missingTarget state ⟨.otherMatches, asker,
      jsonObject [("keys", keys), ("hit", entryValue (toEntryId hit))]⟩ = none := by
  obtain ⟨entry, held⟩ := held
  have there : field (jsonObject [("keys", keys), ("hit", entryValue (toEntryId hit))]) "hit" =
      entryValue (toEntryId hit) := by
    rw [field, at_json]
    rfl
  unfold missingTarget
  dsimp only
  rw [there, FvapiProof.Store.Formats.entry_value_exact, entry_back, held]
  rfl

section Plans

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String} {root : SealedRoot} {pin : ReadPin}

/-- L1 + L2 over a root that the store shows. -/
theorem root_ranked (ground : Ground hash dir limits engine) (shown : Shown hash dir root)
    {keys : Fvapi.Store.Keys} (some' : (toKeys keys).Nonempty) :
    Ranked (toState root.state) (toKeys keys) ((root.shelf.lookup keys).map toEntryId) := by
  have stood := ReadRoot.stood ground shown
  exact shelf_ranked (root_shelves stood.installed.toRootInv)
    (ReadRoot.represented stood ground.limits).2.1.1 fun none' => some' (by rw [none']; rfl)

variable (hash dir limits engine root) in
/-- What a plan has of a list: the first page of the collection that V12 lets it be. -/
structure Has (asker : String) (list : Listing) (made : BoundCollection × Fvapi.Store.Page) :
    Prop where
  chosen : ∀ cell, Chosen hash limits engine (Shown hash dir) cell (list.query asker) none
    ⟨numeral (cell.opened + 1), root, list.query asker, some list.found⟩ made.1 0 made.2
  total : made.2.total = list.found.length
  items : made.2.items = (list.found.take list.first).map entryValue

theorem plan_lists (ground : Ground hash dir limits engine)
    (is : Viewed limits engine (Shown hash dir) root pin) (proper : Proper ask)
    {order : Keys → List EntryId} (orders : Orders (toState root.state) order)
    {made : Fvapi.Lookup.Plan} (ran : Fvapi.Lookup.plan hash root pin ask = .ok made) :
    RelatedLists (Has hash dir limits engine root (caller ask)) (listings ask order)
      made.lists := by
  have valid := (ReadRoot.represented (ReadRoot.stood ground is.1) ground.limits).2.1.1
  have ordered : ∀ {keys : Fvapi.Store.Keys}, (toKeys keys).Nonempty →
      order (toKeys keys) = (root.shelf.lookup keys).map toEntryId := fun some' =>
    ranked_unique (orders _ some') (root_ranked ground is.1 some')
  have ranked := root_ranked ground is.1 proper.nonempty
  unfold listings
  dsimp only
  rw [ordered proper.nonempty]
  cases found : root.shelf.lookup ask.keys with
  | nil =>
    obtain ⟨-, -, -, lists⟩ := plan_miss found ran
    rw [each_single, List.map_map]
    refine (Snapshot.relatedMapLeft _ _ _ _).mpr (mapM_related lists fun given inside one ran => ?_)
    obtain ⟨name, key, alone⟩ := given
    obtain ⟨among, there, some'⟩ := single_facts inside
    obtain ⟨once, known⟩ := ranked_known valid (root_ranked ground is.1 some')
    have names : (FvapiSpec.Json.strText name).length + 2 ≤ 20 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl <;> decide
    show Has hash dir limits engine root (caller ask) ⟨.keyMatches, _, order (toKeys alone), 100⟩
      one
    rw [ordered some']
    have has := listed ground is (collection := .keyMatches) (by simp [matching]) rfl
      (query := (Listing.mk .keyMatches (jsonObject [("keys", keysValue (toKeys ask.keys)),
        ("key_name", .str name)]) ((root.shelf.lookup alone).map toEntryId) 100).query
          (caller ask)) (matches_valid proper among there) rfl once known
      (filters_size proper (by decide) (by
        rw [printSize_canonical, FvapiSpec.Json.canonical]
        omega)) rfl (by rw [← query_is]; exact ran)
    exact ⟨has.1, by rw [has.2.1, List.length_map], has.2.2⟩
  | cons first others =>
    rw [found] at ranked
    obtain ⟨entry, bytes, list, -, -, ran, -, lists, -, -⟩ := plan_hit found ran
    obtain ⟨once, known⟩ := ranked_known valid ranked
    obtain ⟨named, held⟩ := known (toEntryId first) (List.mem_cons_self ..)
    rw [lists]
    refine ⟨?_, trivial⟩
    have has := listed ground is (collection := .otherMatches) (by simp [matching]) rfl
      (query := (Listing.mk .otherMatches (jsonObject [("keys", keysValue (toKeys ask.keys)),
        ("hit", entryValue (toEntryId first))]) (others.map toEntryId) ask.limit).query
          (caller ask)) (others_valid proper named) (hit_there held)
      (List.nodup_cons.mp once).2 (fun identity inside => known identity
        (List.mem_cons_of_mem _ inside)) (filters_size proper (by decide) (entry_size named)) rfl
      (by rw [← query_is]; exact ran)
    exact ⟨has.1, by rw [has.2.1, List.length_map], has.2.2⟩

end Plans

end FvapiProof.Lookup.Lists
