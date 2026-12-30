import FvapiProof.Lookup.Catalog

/-! How long the replies are (contract `docs/contracts/U5-lookup.md` L8, L10): a list is cut at its
number of entries alone; a page of the catalog says no more than the store's own text for it. -/
namespace FvapiProof.Lookup.Bounded

open Fvapi.Json (Value listSize membersSize printSize strSize)
open FvapiSpec.Lookup FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreReads
open FvapiSpec.StoreModel (toKeys)
open FvapiProof.Json.Size
open FvapiProof.Lookup.Forms (at_json)
open FvapiProof.Lookup.Sizes
open FvapiProof.Store (Formats.record_length_bound Formats.fields_member Formats.schema_length_bound
  Formats.weighted_budget)

/-! ## What a page behind an answer is asked for with -/

private theorem keys_bound {value : Value} (means : Denotes keysSchema value) :
    (FvapiSpec.Json.canonical value).length ≤ schemaBound keysSchema := by
  cases value with
  | obj members =>
    refine FvapiProof.Store.Formats.record_length_bound _ members means
      fun field among child there => ?_
    have is := FvapiProof.Store.Formats.fields_member means.2.2 among there
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · exact FvapiProof.Store.Formats.schema_length_bound _ child rfl is
    · exact FvapiProof.Store.Formats.schema_length_bound _ child rfl is
    · cases child with
      | str text =>
        have short := digest_size is
        rw [printSize_canonical] at short
        exact Nat.le_trans short (by decide)
      | null | bool _ | int _ | arr _ | obj _ => exact is.elim
  | null | bool _ | int _ | str _ | arr _ => exact means.elim

private theorem pair_bound {name : String} {schema : Schema} {filters : Value}
    (means : Denotes (.record [required "keys" keysSchema, required name schema]) filters)
    (plain : FvapiProof.Store.Formats.generationSchema schema = true) :
    (FvapiSpec.Json.canonical filters).length ≤
      schemaBound (.record [required "keys" keysSchema, required name schema]) := by
  cases filters with
  | obj members =>
    refine FvapiProof.Store.Formats.record_length_bound _ members means
      fun field among child there => ?_
    have is := FvapiProof.Store.Formats.fields_member means.2.2 among there
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact keys_bound is
    · exact FvapiProof.Store.Formats.schema_length_bound _ child plain is
  | null | bool _ | int _ | str _ | arr _ => exact means.elim

theorem filter_bound {query : Query} (valid : query.Valid) (matched : matching query.collection) :
    printSize query.filters ≤ 2500 := by
  obtain ⟨collection, caller, filters⟩ := query
  obtain ⟨-, means, -⟩ := valid
  rw [printSize_canonical]
  simp only [matching, List.mem_cons, List.not_mem_nil, or_false] at matched
  rcases matched with rfl | rfl
  · exact Nat.le_trans (pair_bound means rfl) (by decide)
  · exact Nat.le_trans (pair_bound means rfl) (by decide)

/-- What there is to know of a list that came with its request. -/
theorem found_known {hash : Hash} {limits : Limits} {S : State} {A : AddressMap} {W : World}
    {r : RecordRef .generation} (rep : Representation hash limits S A W r)
    {collection : Collection} (matched : matching collection) {query : Fvapi.Store.PageQuery}
    {chosen : List EntryId} {items : List Value}
    (denotes : CollectionDenotes (ownOrder chosen) S A W (asked query collection) items) :
    (asked query collection).Valid ∧ items = chosen.map entryValue ∧ chosen.length ≤ maxNumber ∧
      ∀ identity ∈ chosen, entryIdValid identity := by
  obtain ⟨valid, denotes⟩ := denotes
  simp only [matching, List.mem_cons, List.not_mem_nil, or_false] at matched
  rcases matched with rfl | rfl
  all_goals
    obtain ⟨members, is, once, known, items⟩ := denotes
    obtain rfl : members = chosen := is
    refine ⟨valid, items, FvapiProof.Store.Snapshot.knownMembersLength rep.2.1.1 ⟨once, known⟩,
      fun identity inside => ?_⟩
    obtain ⟨entry, found⟩ := known identity inside
    obtain ⟨there, rfl⟩ := (Catalog.entry_at_iff rep.2.1.1).mp found
    exact (Record.entry_kept rep there).1

/-! ## What is said of a list -/

theorem matches_size {count : Nat} (few : count ≤ maxNumber) (items : List Value)
    {cursor : Option String} (wide : ∀ handle ∈ cursor, Hex 32 handle) :
    printSize (matchesText count items cursor) ≤ 144 + listSize items := by
  have count := number_size few
  have list : printSize (.arr items) = listSize items + 2 := printSize_arr items
  unfold matchesText
  cases cursor with
  | none =>
    refine Nat.le_trans (object_size ["count", "items"] rfl (by decide)) ?_
    simp only [optionalValue, Option.toList_none, List.map_nil, List.append_nil, List.map_cons,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega
  | some handle =>
    have handle := hex_size (wide handle rfl)
    refine Nat.le_trans (object_size ["count", "items", "next_cursor"] rfl (by decide)) ?_
    simp only [optionalValue, Option.toList_some, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega

theorem key_size {name key : String} (short : printSize (.str name) ≤ 18)
    (small : printSize (.str key) ≤ 130) {list : Listing} (few : list.found.length ≤ maxNumber)
    {cursor : Option String} (wide : ∀ handle ∈ cursor, Hex 32 handle) :
    printSize (jsonObject ([("key", .str name), ("value", .str key)] ++
      list.shown "matched_count" "matched" cursor)) ≤
        352 + listSize ((list.found.take list.first).map entryValue) := by
  have count := number_size few
  have items := printSize_arr ((list.found.take list.first).map entryValue)
  unfold Listing.shown
  cases cursor with
  | none =>
    refine Nat.le_trans (object_size ["key", "value", "matched_count", "matched"] rfl
      (by decide)) ?_
    simp only [optionalValue, Option.toList_none, List.map_nil, List.append_nil, List.cons_append,
      List.nil_append, List.map_cons, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil]
    omega
  | some handle =>
    have handle := hex_size (wide handle rfl)
    refine Nat.le_trans (object_size ["key", "value", "matched_count", "matched", "next_cursor"]
      rfl (by decide)) ?_
    simp only [optionalValue, Option.toList_some, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega

/-! ## What is said of an entry -/

theorem bundle_size {payload : Value} (means : Denotes (payloadSchema .entryRevision) payload) :
    printSize (bundleText payload) ≤ 298 := by
  obtain ⟨-, archive⟩ := Record.has means (List.mem_of_getElem? (i := 12) rfl)
  obtain ⟨-, unpacked⟩ := Record.has means (List.mem_of_getElem? (i := 13) rfl)
  obtain ⟨-, digest⟩ := Record.has archive (List.mem_of_getElem? (i := 0) rfl)
  obtain ⟨-, packed⟩ := Record.has archive (List.mem_of_getElem? (i := 1) rfl)
  obtain ⟨text, digest, hex⟩ := Record.hash_text digest
  obtain ⟨n, packed, few⟩ := Record.number_value packed
  obtain ⟨m, unpacked, -, few'⟩ := Record.positive_value unpacked
  have front : ∀ c ∈ "/v1/bundles/".toList, plain c = true := by decide
  have path : printSize (.str ("/v1/bundles/" ++ text)) = 78 := by
    rw [plain_size fun c inside => ?_, String.utf8ByteSize_append, hex.1]
    · rfl
    · rw [String.toList_append] at inside
      rcases List.mem_append.mp inside with inside | inside
      · exact front c inside
      · exact hex_plain hex c inside
  have digits := hex_size hex
  have packed_ := number_size few
  have unpacked_ := number_size few'
  unfold bundleText
  dsimp only
  rw [Record.text_back digest]
  erw [digest, packed, unpacked]
  refine Nat.le_trans (object_size ["sha256", "path", "packed_bytes", "unpacked_bytes"] rfl
    (by decide)) ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  omega

theorem row_size {row : Value} (means : Denotes (payloadSchema .rowRevision) row) :
    printSize (jsonObject [("id", field row "id"), ("state", field row "state")]) ≤ 110 := by
  obtain ⟨-, id⟩ := Record.has means (List.mem_of_getElem? (i := 1) rfl)
  obtain ⟨-, state⟩ := Record.has means (List.mem_of_getElem? (i := 4) rfl)
  have id := FvapiProof.Store.Formats.schema_length_bound _ _ rfl id
  have state := FvapiProof.Store.Formats.schema_length_bound _ _ rfl state
  rw [← printSize_canonical] at id state
  have id := Nat.le_trans id (show _ ≤ 34 by decide)
  have state := Nat.le_trans state (show _ ≤ 14 by decide)
  refine Nat.le_trans (object_size ["id", "state"] rfl (by decide)) ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  omega

private theorem inside_of {members : List (String × Value)} {name : String} {value : Value}
    (is : member (.obj members) name = some value) : (name, value) ∈ members := by
  unfold member at is
  obtain ⟨found, there, rfl⟩ := Option.map_eq_some_iff.mp is
  have same := List.find?_some there
  simp only [beq_iff_eq] at same
  rw [← same]
  exact List.mem_of_find?_eq_some there

private theorem commas (members : List (String × Value)) :
    ((members.map fun one => (one.1, memberSize one + 1)).map Prod.snd).sum =
      (members.map memberSize).sum + members.length := by
  induction members with
  | nil => rfl
  | cons one rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- The catalog says less of an entry than its record. -/
theorem fields_size {payload : Value} (means : Denotes (payloadSchema .entryRevision) payload) :
    printSize (jsonObject (entryFields payload)) ≤ printSize payload := by
  cases payload with
  | obj members =>
    have held : ∀ name ∈ ["id", "revision", "title", "entry_kind", "claim", "subject", "targets",
        "toolchain", "licence_spdx", "terms", "unpacked_bytes", "admitted_ms"],
        (name, field (.obj members) name) ∈ members := by
      have at_ : ∀ {name : String} {schema : Schema}, (name, true, schema) ∈ _ →
        (name, field (.obj members) name) ∈ members := fun included =>
          inside_of (Record.has means included).1
      intro name among
      simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact at_ (List.mem_of_getElem? (i := 1) rfl)
      · exact at_ (List.mem_of_getElem? (i := 2) rfl)
      · exact at_ (List.mem_of_getElem? (i := 3) rfl)
      · exact at_ (List.mem_of_getElem? (i := 4) rfl)
      · exact at_ (List.mem_of_getElem? (i := 5) rfl)
      · exact at_ (List.mem_of_getElem? (i := 6) rfl)
      · exact at_ (List.mem_of_getElem? (i := 7) rfl)
      · exact at_ (List.mem_of_getElem? (i := 9) rfl)
      · exact at_ (List.mem_of_getElem? (i := 10) rfl)
      · exact at_ (List.mem_of_getElem? (i := 11) rfl)
      · exact at_ (List.mem_of_getElem? (i := 13) rfl)
      · exact at_ (List.mem_of_getElem? (i := 15) rfl)
    have kind : strSize "kind" = 6 := by rw [strSize_eq]; decide
    have entry_kind : strSize "entry_kind" = 12 := by rw [strSize_eq]; decide
    have has_checker : strSize "has_checker" = 13 := by rw [strSize_eq]; decide
    have unpacked : strSize "unpacked_bytes" = 16 := by rw [strSize_eq]; decide
    have admitted : strSize "admitted_ms" = 13 := by rw [strSize_eq]; decide
    have flag : ∀ is : Bool, printSize (.bool is) ≤ 5 := by
      intro is
      cases is <;> simp [printSize]
    have code : ∀ value, member (.obj members) "code" = some value → ("code", value) ∈ members :=
      fun _ => inside_of
    show printSize (Value.object (entryFields (.obj members))) ≤ membersSize members + 2
    unfold entryFields
    generalize member (.obj members) "code" = extra at code ⊢
    have whole := FvapiProof.Store.Formats.weighted_budget
      (((["id", "revision", "title", "claim", "subject", "targets", "toolchain", "licence_spdx",
        "terms"].map fun name =>
          (name, memberSize (name, field (.obj members) name) + 1)) ++
        [("entry_kind", memberSize ("kind", field (.obj members) "entry_kind") + 1),
          ("unpacked_bytes", 17), ("admitted_ms", 14)]) ++
        extra.toList.map fun value => ("code", memberSize ("code", value) + 1))
      (members.map fun one => (one.1, memberSize one + 1))
      (by
        cases extra with
        | none =>
          exact (show (["id", "revision", "title", "claim", "subject", "targets", "toolchain",
            "licence_spdx", "terms", "entry_kind", "unpacked_bytes", "admitted_ms"] :
              List String).Nodup by decide)
        | some value =>
          exact (show (["id", "revision", "title", "claim", "subject", "targets", "toolchain",
            "licence_spdx", "terms", "entry_kind", "unpacked_bytes", "admitted_ms", "code"] :
              List String).Nodup by decide))
      fun item inside => ?_
    · rw [commas] at whole
      have flag := flag (member (.obj members) "checker").isSome
      rw [printSize_object, membersSize_closed]
      cases extra <;>
        simp only [optionalValue, Option.toList_none, Option.toList_some, id, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.sum_cons,
          List.sum_nil, List.length_cons, List.length_nil, memberSize] at whole ⊢ <;>
        omega
    · rcases List.mem_append.mp inside with inside | inside
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;>
          refine ⟨_, List.mem_map.mpr ⟨_, held _ (by simp), rfl⟩, rfl, ?_⟩ <;>
          simp only [memberSize] <;> omega
      · obtain ⟨value, is, rfl⟩ := List.mem_map.mp inside
        exact ⟨_, List.mem_map.mpr ⟨_, code value (Option.mem_toList.mp is), rfl⟩, rfl,
          Nat.le_refl _⟩
  | null | bool _ | int _ | str _ | arr _ => exact means.elim

/-! ## A page of the catalog -/

theorem items_size {hash : Hash} {limits : Limits} {S : State} {A : AddressMap} {W : World}
    {r : RecordRef .generation} (rep : Representation hash limits S A W r) :
    ∀ {members : List EntryId} {items : List Value},
      (∀ identity ∈ members, ∃ entry, entryAt S identity = some entry) →
      snapshots A W (members.map LogicalRef.entry) items → ∀ item ∈ items,
        printSize (jsonObject (entryFields (field item "payload"))) ≤ printSize item
  | [], [], _, _ => nofun
  | [], _ :: _, _, shown => shown.elim
  | _ :: _, [], _, shown => shown.elim
  | identity :: rest, _ :: items, known, shown => by
    obtain ⟨⟨payload, held, rfl⟩, shown⟩ := shown
    intro item inside
    rcases List.mem_cons.mp inside with rfl | inside
    · obtain ⟨entry, found⟩ := known identity (List.mem_cons_self ..)
      obtain ⟨there, rfl⟩ := (Catalog.entry_at_iff rep.2.1.1).mp found
      obtain rfl := Option.some.inj ((Catalog.entry_record rep there).symm.trans held)
      have small := fields_size (Record.entry_kept rep there).2.1.1
      have payload : field (jsonObject [("record", refValue (A (.entry entry.identity))),
          ("payload", entry.payload)]) "payload" = entry.payload := by
        rw [field, at_json]
        rfl
      rw [payload]
      refine Nat.le_trans small ?_
      show _ ≤ printSize (Value.object _)
      rw [printSize_object]
      simp only [List.map_cons, List.sum_cons, memberSize]
      omega
    · exact items_size rep (fun other there => known other (List.mem_cons_of_mem _ there)) shown
        item inside

private theorem list_size {α : Type} {f g : α → Value} : ∀ {items : List α},
    (∀ item ∈ items, printSize (f item) ≤ printSize (g item)) →
      listSize (items.map f) ≤ listSize (items.map g) := by
  intro items each
  rw [listSize_closed, listSize_closed, List.length_map, List.length_map]
  have : ((items.map f).map printSize).sum ≤ ((items.map g).map printSize).sum := by
    induction items with
    | nil => exact Nat.le_refl 0
    | cons item rest ih =>
      have here := each item (List.mem_cons_self ..)
      have ih := ih fun other inside => each other (List.mem_cons_of_mem _ inside)
      simp only [List.map_cons, List.sum_cons]
      omega
  omega

theorem catalog_size {state : State} {query : Query} {engine number : String} {position : Nat}
    {page : Page} {handle : Option String} (less : ∀ item ∈ page.items,
      printSize (jsonObject (entryFields (field item "payload"))) ≤ printSize item) :
    printSize (catalogText state.counters.catalog
      (page.items.map fun item => field item "payload") handle) ≤
        printSize (cursorText state query engine number position page handle) := by
  have items : listSize (page.items.map ((fun payload => jsonObject (entryFields payload)) ∘
      fun item => field item "payload")) ≤ listSize page.items := by
    have less := list_size (g := id) less
    rw [List.map_id] at less
    exact less
  have revision : strSize "catalog_revision" = 18 := by rw [strSize_eq]; decide
  have entries_ : strSize "entries" = 9 := by rw [strSize_eq]; decide
  have items_ : strSize "items" = 7 := by rw [strSize_eq]; decide
  have summary : 21 + printSize (.int state.counters.catalog) ≤ printSize (summary state) := by
    show _ ≤ printSize (Value.object _)
    rw [printSize_object]
    simp only [List.map_cons, List.sum_cons, memberSize]
    omega
  have list := printSize_arr ((page.items.map fun item => field item "payload").map fun payload =>
    jsonObject (entryFields payload))
  rw [List.map_map] at list
  have list' := printSize_arr page.items
  unfold catalogText cursorText heading
  show printSize (Value.object _) ≤ printSize (Value.object _)
  rw [printSize_object, printSize_object, List.map_map]
  cases handle with
  | none =>
    simp only [optionalValue, Option.toList_none, List.map_nil, List.append_nil, List.cons_append,
      List.nil_append, List.map_cons, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, memberSize]
    omega
  | some handle =>
    simp only [optionalValue, Option.toList_some, List.map_nil, List.cons_append, List.nil_append,
      List.map_cons, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, memberSize]
    omega

/-- Any page is within its budget, but for one of a single item | of none. -/
theorem page_fits {items : List Value} {position limit budget : Nat}
    {size : List Value → Bool → Nat} {page : Page}
    (exact : PageExact items position limit budget size page) :
    page.items = [] ∨ page.items.length = 1 ∨ size page.items page.next.isSome ≤ budget := by
  obtain ⟨-, -, -, -, -, -, -, -, next, none', whole⟩ := exact
  by_cases empty : items.drop position = []
  · exact .inl (List.eq_nil_of_length_eq_zero (none' empty))
  · obtain ⟨-, whole⟩ := whole empty
    split at whole
    · exact .inr (.inl whole)
    · refine .inr (.inr ?_)
      have more : page.next.isSome =
          decide (page.items.length < (items.drop position).length) := by
        rw [next]
        split
        · rename_i follows
          rw [decide_eq_true follows]
          rfl
        · rename_i ends
          rw [decide_eq_false ends]
          rfl
      rw [more]
      exact whole.1

theorem empty_size {revision : Nat} (small : revision ≤ maxNumber) {cursor : Option String}
    (wide : ∀ handle ∈ cursor, Hex 32 handle) :
    printSize (catalogText revision [] cursor) ≤ 144 := by
  have revision := number_size small
  have list : printSize (.arr []) = 2 := rfl
  unfold catalogText
  cases cursor with
  | none =>
    refine Nat.le_trans (object_size ["catalog_revision", "entries"] rfl (by decide)) ?_
    simp only [optionalValue, Option.toList_none, List.map_nil, List.append_nil, List.map_cons,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega
  | some handle =>
    have handle := hex_size (wide handle rfl)
    refine Nat.le_trans (object_size ["catalog_revision", "entries", "next_cursor"] rfl
      (by decide)) ?_
    simp only [optionalValue, Option.toList_some, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega

/-! ## An answer -/

theorem few_named {state : State} (valid : state.Valid) {found : List EntryId}
    (known : found.Nodup ∧ ∀ identity ∈ found, entryIdValid identity ∧
      ∃ entry, entryAt state identity = some entry) :
    found.length ≤ maxNumber ∧ ∀ identity ∈ found, entryIdValid identity :=
  ⟨FvapiProof.Store.Snapshot.knownMembersLength valid
    ⟨known.1, fun identity inside => (known.2 identity inside).2⟩,
    fun identity inside => (known.2 identity inside).1⟩

theorem front_size {found : List EntryId} (named : ∀ identity ∈ found, entryIdValid identity)
    (n : Nat) : listSize ((found.take n).map entryValue) ≤ 209 * n := by
  have size := entries_size (list := found.take n) fun identity inside =>
    named identity (List.mem_of_mem_take inside)
  have short := List.length_take_le n found
  omega

theorem each_facts {keys : Keys} (valid : keys.Valid) {given : String × String × Keys}
    (inside : given ∈ each keys) : printSize (.str given.1) ≤ 18 ∧
      printSize (.str given.2.1) ≤ 130 ∧ given.2.2.Nonempty := by
  have short : ∀ name ∈ ["spec_id", "artifact_sha256", "statement_digest"],
      printSize (.str name) ≤ 18 := by
    intro name among
    rw [printSize_canonical]
    revert name
    decide
  unfold each at inside
  simp only [List.mem_append, List.mem_map, Option.mem_toList] at inside
  rcases inside with (⟨key, is, rfl⟩ | ⟨key, is, rfl⟩) | ⟨key, is, rfl⟩
  · exact ⟨short _ (by simp), ident_size (valid.1 key is), nofun⟩
  · exact ⟨short _ (by simp),
      Nat.le_trans (Nat.le_of_eq (hex_size (valid.2.1 key is))) (by decide), nofun⟩
  · exact ⟨short _ (by simp), Nat.le_trans (digest_size (valid.2.2 key is)) (by decide), nofun⟩

theorem each_few (keys : Keys) : (each keys).length ≤ 3 := by
  obtain ⟨_ | _, _ | _, _ | _⟩ := keys <;> simp [each]

/-- What a miss says of its keys. -/
theorem parts_size {keys : Keys} (valid : keys.Valid) {lists : List (Listing × Option String)}
    (small : ∀ part ∈ lists, (part.1.found.length ≤ maxNumber ∧
      ∀ identity ∈ part.1.found, entryIdValid identity) ∧ part.1.first = 100 ∧
        ∀ handle ∈ part.2, Hex 32 handle) :
    listSize (((each keys).zip lists).map fun part =>
      jsonObject ([("key", .str part.1.1), ("value", .str part.1.2.1)] ++
        part.2.1.shown "matched_count" "matched" part.2.2)) ≤ 63758 := by
  have parts := FvapiProof.Store.Formats.canonical_list_length_le 21252
    (((each keys).zip lists).map fun part =>
      jsonObject ([("key", .str part.1.1), ("value", .str part.1.2.1)] ++
        part.2.1.shown "matched_count" "matched" part.2.2)) fun value inside => ?_
  · rw [← listSize_canonical, List.length_map] at parts
    have count := each_few keys
    have fewer := List.length_zip (l₁ := each keys) (l₂ := lists)
    omega
  · obtain ⟨part, among, rfl⟩ := List.mem_map.mp inside
    obtain ⟨given, there⟩ := List.of_mem_zip among
    obtain ⟨short, small', -⟩ := each_facts valid given
    obtain ⟨⟨few, named⟩, first, wide⟩ := small _ there
    rw [← printSize_canonical]
    have size := key_size short small' few wide
    have front := front_size named part.2.1.first
    rw [first] at front size
    omega

theorem reply_size {state : State} (valid : state.Valid) {ask : Fvapi.Lookup.Ask}
    (proper : Proper ask) {order : Keys → List EntryId} (orders : Orders state order)
    (kept : ∀ entry ∈ state.entries, Denotes (payloadSchema .entryRevision) entry.payload)
    {cursors : List (Option String)}
    (wide : ∀ cursor ∈ cursors, ∀ handle ∈ cursor, Hex 32 handle) {row : Value}
    (told : order (toKeys ask.keys) = [] → Denotes (payloadSchema .rowRevision) row) :
    printSize (reply state ask order cursors row).body ≤ 262144 := by
  have known := Lists.ranked_known valid (orders _ proper.nonempty)
  unfold reply listings
  dsimp only
  cases found : order (toKeys ask.keys) with
  | cons pick others =>
    rw [found] at known
    obtain ⟨few, named⟩ := few_named valid known
    obtain ⟨-, entry, held⟩ := known.2 pick (List.mem_cons_self ..)
    obtain ⟨there, rfl⟩ := (Catalog.entry_at_iff valid).mp held
    dsimp only [List.head?_cons, Option.bind_some]
    rw [held]
    dsimp only
    have outcome : printSize (.str "hit") ≤ 5 := by rw [printSize_canonical]; decide
    have name := ident_size (named entry.identity (List.mem_cons_self ..)).1
    have revision := number_size (named entry.identity (List.mem_cons_self ..)).2.2
    have bundle := bundle_size (kept entry there)
    cases cursors with
    | nil =>
      refine Nat.le_trans (object_size ["outcome", "entry", "revision", "bundle"] rfl
        (by decide)) ?_
      simp only [List.zip_nil_right, List.map_nil, List.append_nil, List.map_cons, List.sum_cons,
        List.sum_nil, List.length_cons, List.length_nil]
      omega
    | cons cursor rest =>
      have list : printSize (jsonObject (Listing.shown ⟨.otherMatches, jsonObject
          [("keys", keysValue (toKeys ask.keys)), ("hit", entryValue entry.identity)], others,
            ask.limit⟩ "count" "items" cursor)) ≤ _ := matches_size (count := others.length)
        (Nat.le_of_succ_le (by simpa only [List.length_cons] using few))
        ((others.take ask.limit).map entryValue) (wide cursor (List.mem_cons_self ..))
      have front := front_size (fun identity inside =>
        named identity (List.mem_cons_of_mem _ inside)) ask.limit
      have limit := proper.limit.2
      refine Nat.le_trans (object_size ["outcome", "entry", "revision", "bundle",
        "other_matches"] rfl (by decide)) ?_
      simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil]
      omega
  | nil =>
    show printSize (jsonObject [("error", .str "miss"), ("detail", .str "no entry holds every key"),
      ("keys", .arr (((each (toKeys ask.keys)).zip (((each (toKeys ask.keys)).map fun given =>
        (⟨.keyMatches, jsonObject [("keys", keysValue (toKeys ask.keys)),
          ("key_name", .str given.1)], order given.2.2, 100⟩ : Listing)).zip cursors)).map
            fun part => jsonObject ([("key", .str part.1.1), ("value", .str part.1.2.1)] ++
              part.2.1.shown "matched_count" "matched" part.2.2))),
      ("row", jsonObject [("id", field row "id"), ("state", field row "state")])]) ≤ _
    have row := row_size (told found)
    have error : printSize (.str "miss") ≤ 6 := by rw [printSize_canonical]; decide
    have detail : printSize (.str "no entry holds every key") ≤ 26 := by
      rw [printSize_canonical]
      decide
    refine Nat.le_trans (object_size ["error", "detail", "keys", "row"] rfl (by decide)) ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, printSize_arr]
    have parts := parts_size proper.keys (lists := ((each (toKeys ask.keys)).map
      fun given => ⟨.keyMatches, jsonObject [("keys", keysValue (toKeys ask.keys)),
        ("key_name", .str given.1)], order given.2.2, 100⟩).zip cursors) fun part inside => ?_
    · omega
    · obtain ⟨list, cursor⟩ := part
      obtain ⟨among, cursor_⟩ := List.of_mem_zip inside
      obtain ⟨given, there, rfl⟩ := List.mem_map.mp among
      have some' := (each_facts proper.keys there).2.2
      exact ⟨few_named valid (Lists.ranked_known valid (orders _ some')), rfl, wide cursor cursor_⟩

end FvapiProof.Lookup.Bounded
