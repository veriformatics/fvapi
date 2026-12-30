import FvapiProof.Store.Matches
import FvapiProof.StoreNative.ReadRoot
import FvapiProof.Store.ReadTexts

/-! What a collection of a shown root holds (contract `docs/contracts/U4B-native.md` § 4, O7
*Readers*): the members that the store finds = the reviewed read in the store's own order; a page
without cursors, a first page of a collection that cursors go through. -/
open private Fvapi.Store.matchedMembers from Fvapi.Store.Members
open private Fvapi.Store.objectAddress Fvapi.Store.CandidateData.objects from Fvapi.Store.Candidates

namespace FvapiProof.Store.ReadLists

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreReads
open FvapiSpec.StoreModel
open Fvapi.Json (Value)
open Fvapi.Store (BoundCollection Members PageItem PageQuery ReadPin SealedRoot
  collectionMissingTarget readMembers structuralCollectionSelector)
open FvapiSpec.StoreHistory (readable)
open FvapiProof.Store.LivePin (pinRoot)
open FvapiProof.Store.ReadPages (listOf)
open FvapiProof.Store.ReadRoot
open FvapiProof.Store.ReadTexts

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String} {root : SealedRoot} {pin : ReadPin}

/-! The root as the reviewed reads take it. -/

theorem address_same (a b : Bool × String) :
    (Fvapi.Store.addressCompare a b == .eq) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  cases a <;> cases b <;> simp [Fvapi.Store.addressCompare]

/-- The objects that a root holds are a finite list: the reviewed world of its reads is bound. -/
theorem world_bound (data : Fvapi.Store.CandidateData) :
    FvapiSpec.Store.WorldBound (Convert.world data.world) := by
  have found : ∀ key, (Fvapi.Store.cached data.cache key).map Fvapi.Store.CacheEntry.bytes =
      (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress key) := by
    intro key
    unfold Fvapi.Store.cached Fvapi.Store.CandidateData.cache
    rw [List.find?_map, Option.map_map]
    have same : ((fun item : Fvapi.Store.CacheEntry => item.key == key) ∘
        fun entry : (Bool × String) × Fvapi.Store.Bytes =>
          (⟨⟨if entry.1.1 then .record else .blob, ⟨entry.1.2⟩⟩, entry.2, .black⟩ :
            Fvapi.Store.CacheEntry)) =
        fun entry => Fvapi.Store.addressCompare entry.1 (Fvapi.Store.objectAddress key) == .eq := by
      funext entry
      rw [address_same]
      obtain ⟨⟨record, hex⟩, bytes⟩ := entry
      obtain ⟨space, ⟨digest⟩⟩ := key
      apply Bool.eq_iff_iff.mpr
      cases record <;> cases space <;> simp [Fvapi.Store.objectAddress]
    refine Eq.trans (congrArg _ (congrArg (List.find? · _) same)) ?_
    cases held : (Fvapi.Store.CandidateData.objects data).toList.find? fun entry =>
        Fvapi.Store.addressCompare entry.1 (Fvapi.Store.objectAddress key) == .eq with
    | none =>
      have missing := Std.ExtTreeMap.find?_toList_eq_none_iff_not_mem.mp held
      rw [Std.ExtTreeMap.get?_eq_getElem?]
      simpa using (Std.ExtTreeMap.getElem?_eq_none missing).symm
    | some entry =>
      have there :=
        (Std.ExtTreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some.mp held).2
      rw [Std.ExtTreeMap.get?_eq_getElem?, there]
      rfl
  have same : data.world = Fvapi.Store.cacheWorld data.cache := by
    have records : ∀ reference, data.world.records reference =
        (Fvapi.Store.cacheWorld data.cache).records reference := by
      intro reference
      have here := found (Fvapi.Store.objectKey (.record reference))
      unfold Fvapi.Store.CandidateData.world Fvapi.Store.cacheWorld
      simp only [← here, bind, Option.bind_map, Function.comp_def]
      cases Fvapi.Store.cached data.cache (Fvapi.Store.objectKey (.record reference)) with
      | none => rfl
      | some item =>
        simp only [Option.bind_some]
        cases Fvapi.Store.decodeRecord reference.kind item.bytes <;> rfl
    show Fvapi.Store.World.mk _ _ = Fvapi.Store.World.mk _ _
    congr 1
    · funext reference
      exact (found _).symm
    · funext reference
      exact records reference
  rw [same]
  exact ⟨_, Formats.cache_world_exact _⟩

def seen (engine : String) (root : SealedRoot) : SnapshotData where
  instanceId := engine
  root := ⟨toDigest root.reference.digest, root.reference.bytes⟩
  state := toState root.state
  address := toAddress root.data.address
  world := Convert.world root.data.world
  worldBinding := world_bound root.data

theorem seen_is : Seen engine root (seen engine root) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! The store's own order: rows + catalog by their ids, each id once. -/

section Order

variable {S : State} {caller : String}

/-- One caller's current rows have ids of their own. -/
theorem current_unique (valid : S.Valid) {a b : Row} (first : a ∈ currentRows S)
    (second : b ∈ currentRows S) (caller : a.caller = b.caller) (id : a.id = b.id) : a = b := by
  obtain ⟨first, newA⟩ := List.mem_filter.mp first
  obtain ⟨second, newB⟩ := List.mem_filter.mp second
  rw [← caller, ← id] at newB
  cases newest : latestRow S a.caller a.id with
  | none => simp [newest] at newA
  | some row =>
    simp only [newest, Option.map_some, Option.getD_some, beq_iff_eq] at newA newB
    exact SnapshotCollections.row_key_unique valid first second caller id (newA.symm.trans newB)

theorem rows_ascend (valid : S.Valid) (filters : Value) :
    ((toCollectionSelector structuralCollectionSelector).rows S caller filters).Pairwise
      fun a b => a.id < b.id := by
  obtain ⟨distinct, members⟩ := Snapshot.structuralRowsExact S caller filters valid
  have sorted : ((toCollectionSelector structuralCollectionSelector).rows S caller
      filters).Pairwise fun a b => a.id ≤ b.id := by
    unfold toCollectionSelector structuralCollectionSelector
    refine List.pairwise_map.mpr ((List.pairwise_mergeSort
      (fun a b c first second => by
        simp only [decide_eq_true_eq] at first second ⊢
        exact String.le_trans first second)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact String.le_total a.id b.id) _).imp fun {a b} less => ?_)
    simpa [toRow] using less
  refine (sorted.and distinct).imp_of_mem fun {a b} first second both => ?_
  have hasA := (members a).mp first
  have hasB := (members b).mp second
  refine Std.lt_of_le_of_ne both.1 fun same => both.2 ?_
  exact current_unique valid hasA.1 hasB.1 (hasA.2.1.trans hasB.2.1.symm) same

theorem catalog_ascends (valid : S.Valid) :
    ((toCollectionSelector structuralCollectionSelector).catalog S caller).Pairwise
        (fun a b => a.id < b.id) ∧
      ∀ entry, entry ∈ (toCollectionSelector structuralCollectionSelector).catalog S caller ↔
        IndexDenotes S .entryHeads (.entryHead entry) := by
  have mappedValid : (toState (fromState S)).Valid := by
    simpa only [stateSpecRoundTrip] using valid
  have checked := FvapiProof.Store.Model.indexExact (fromState S) .entryHeads mappedValid
  have verified : IndexExact S .entryHeads
      ((Fvapi.Store.index (fromState S) .entryHeads).map toIndexItem) := by
    simpa only [stateSpecRoundTrip, toIndexKind] using checked
  have mapped : (toCollectionSelector structuralCollectionSelector).catalog S caller =
      Snapshot.headIdentities ((Fvapi.Store.index (fromState S) .entryHeads).map toIndexItem) := by
    simp only [toCollectionSelector, structuralCollectionSelector, Snapshot.headIdentities,
      List.map_filterMap, List.filterMap_map, Function.comp_def]
    congr 1
    funext item
    cases item <;> rfl
  rw [mapped]
  refine ⟨?_, fun entry => (Snapshot.headIdentityMembers _ entry).trans (verified.2.2 _)⟩
  unfold Snapshot.headIdentities
  rw [List.pairwise_filterMap]
  refine verified.2.1.imp fun {a b} less x pickedA y pickedB => ?_
  cases a <;> simp only [reduceCtorEq, Option.some.injEq] at pickedA
  cases b <;> simp only [reduceCtorEq, Option.some.injEq] at pickedB
  subst pickedA pickedB
  simpa [indexKey, KeyLess, AtomLess] using less

theorem own_order (valid : S.Valid) {address : AddressMap} {world : World} {query : Query}
    {items : List Value} (chosen : List EntryId) (unmatched : ¬ matching query.collection)
    (denotes : CollectionDenotes Snapshot.structuralCollectionPolicy S address world query items) :
    CollectionDenotes (ownOrder chosen) S address world query items := by
  obtain ⟨collection, caller, filters⟩ := query
  cases collection
  case otherMatches | keyMatches => exact absurd (by simp [matching]) unmatched
  case rows =>
    obtain ⟨asked, rows, is, rest⟩ := denotes
    refine ⟨asked, rows, ?_, rest⟩
    rw [show rows = _ from is]
    exact rows_ascend valid filters
  case catalog =>
    obtain ⟨asked, members, is, rest⟩ := denotes
    refine ⟨asked, members, ?_, rest⟩
    rw [show members = _ from is]
    exact catalog_ascends valid
  all_goals exact denotes

end Order

/-! What is read. -/

theorem refusal_is (cause : Fvapi.Store.PinError) :
    refusal (toPinError cause) = Fvapi.Store.pinError cause := by
  cases cause with
  | busy resource => cases resource <;> rfl
  | _ => rfl

/-- The members of a collection that needs none from outside, or what refuses them. -/
theorem read_own (stood : Stood hash root) (valid : limits.Valid) (chosen : List EntryId)
    {collection : Collection} (unmatched : ¬ matching collection) (caller : String)
    (filters : Value) (owner : Option Fvapi.Store.BlobRef) :
    (∃ cause, SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen)
        (seen engine root) ⟨collection, caller, filters⟩ (.error cause) ∧
      readMembers (pinRoot root) (pinRoot root).data caller (collectionName collection) filters
        owner hash = .error (refusal cause)) ∨
    ∃ members items, readMembers (pinRoot root) (pinRoot root).data caller
        (collectionName collection) filters owner hash = .ok members ∧
      (listOf members).mapM (PageItem.value (pinRoot root) hash) = .ok items ∧
      SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen) (seen engine root)
        ⟨collection, caller, filters⟩ (.ok items) := by
  have means := represented stood valid
  have served := served stood valid
  have plain : collectionName collection ∉ ["other_matches", "key_matches"] := by
    cases collection <;> first | decide | exact absurd (by simp [matching]) unmatched
  have exact := Members.members_exact served plain (pinRoot root).data caller filters owner
  rw [Formats.hash_roundtrip_prod] at exact
  obtain ⟨refuses, answers⟩ := exact
  have native := FvapiProof.Store.Snapshot.queryValidExact
    ⟨fromCollection collection, caller, filters⟩
  have back : toQuery ⟨fromCollection collection, caller, filters⟩ =
      ⟨collection, caller, filters⟩ := by cases collection <;> rfl
  rw [back] at native
  by_cases asked : (⟨collection, caller, filters⟩ : Query).Valid
  · have target := SnapshotCollections.missing_exact root.state ⟨collection, caller, filters⟩ asked
    rw [name_is] at target
    have pass := SnapshotCollections.guard_pass asked
    rw [name_is] at pass
    cases gone : collectionMissingTarget root.state caller (collectionName collection) filters with
    | some cause =>
      rw [show collectionMissingTarget root.state _ (collectionName collection) _ = _ from gone]
        at target
      refine .inl ⟨toPinError cause, .missing asked means target.symm, ?_⟩
      rw [refusal_is]
      refine refuses _ ?_
      unfold Fvapi.Store.readCollectionWithSelector
      rw [ite_eq_right pass]
      simp only [show (pinRoot root).state = root.state from rfl, gone]
      rfl
    | none =>
      rw [show collectionMissingTarget root.state _ (collectionName collection) _ = _ from gone]
        at target
      have data := pinned_data stood
      obtain ⟨items, read, denotes⟩ := SnapshotCollections.read_exact (root := pinRoot root)
        (by rw [data]; exact means) served.locals served.ascend
        (toCollectionSelector structuralCollectionSelector) Snapshot.structuralCollectionPolicy
        Snapshot.structuralCollectionLaws Snapshot.structuralCollectionBridge
        ⟨collection, caller, filters⟩ asked target.symm
      rw [name_is, collectionSelectorRoundTrip, Formats.hash_roundtrip_prod] at read
      rw [data] at denotes
      obtain ⟨members, found, values⟩ := answers items read
      exact .inr ⟨members, items, found, values, .ok means target.symm
        (own_order means.2.1.1 chosen unmatched denotes)⟩
  · refine .inl ⟨.invalid, .invalid (.inl asked), ?_⟩
    have bad : ¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
        ¬ Fvapi.Store.collectionFilterValid (collectionName collection) filters ∨
        ¬ Fvapi.Store.JsonValid filters := by
      rw [← name_is]
      apply Classical.byContradiction
      intro none
      simp only [not_or, Decidable.not_not] at none
      exact asked (native.mp ⟨none.1, none.2.2, none.2.1⟩)
    unfold readMembers
    rw [ite_eq_left bad]
    rfl

/-- The members of a list of matches as its request has brought them. -/
theorem read_matched (stood : Stood hash root) (valid : limits.Valid) {collection : Collection}
    (matched : matching collection) {caller : String} {filters : Value}
    {owner : Option Fvapi.Store.BlobRef} {members : Members}
    (found : readMembers (pinRoot root) (pinRoot root).data caller (collectionName collection)
      filters owner hash = .ok members) :
    ∃ chosen items, (listOf members).mapM (PageItem.value (pinRoot root) hash) = .ok items ∧
      SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen) (seen engine root)
        ⟨collection, caller, filters⟩ (.ok items) := by
  have means := represented stood valid
  have named : collectionName collection ∈ ["other_matches", "key_matches"] := by
    simp only [matching, List.mem_cons, List.not_mem_nil, or_false] at matched
    rcases matched with rfl | rfl <;> decide
  unfold readMembers at found
  by_cases pass : ¬ Fvapi.Store.ScalarDenotes .token (.str caller) ∨
      ¬ Fvapi.Store.collectionFilterValid (collectionName collection) filters ∨
      ¬ Fvapi.Store.JsonValid filters
  · rw [ite_eq_left pass] at found
    cases found
  rw [ite_eq_right pass, ite_eq_left named] at found
  dsimp only at found
  rw [Matches.entry_lookup] at found
  have asked : (⟨collection, caller, filters⟩ : Query).Valid := by
    have native := FvapiProof.Store.Snapshot.queryValidExact
      ⟨fromCollection collection, caller, filters⟩
    have back : toQuery ⟨fromCollection collection, caller, filters⟩ =
        ⟨collection, caller, filters⟩ := by cases collection <;> rfl
    rw [back] at native
    simp only [not_or, Decidable.not_not] at pass
    refine native.mp ⟨pass.1, pass.2.2, ?_⟩
    rw [name_is]
    exact pass.2.1
  cases checked : Fvapi.Store.matchedMembers (Fvapi.Store.entryAt (pinRoot root).state)
      (pinRoot root).data caller (collectionName collection) filters owner hash with
  | error error => rw [checked] at found; cases found
  | ok kept =>
    rw [checked] at found
    cases found
    obtain ⟨here, distinct, held⟩ := Matches.matched_facts checked
    refine ⟨kept.map toEntryId, kept.map Fvapi.Store.entryValue,
      Matches.matched_items _ _ _, .ok means ?_ ⟨asked, ?_⟩⟩
    · have target := SnapshotCollections.missing_exact root.state ⟨collection, caller, filters⟩
        asked
      rw [name_is] at target
      refine target.symm.trans ?_
      simp only [matching, List.mem_cons, List.not_mem_nil, or_false] at matched
      rcases matched with rfl | rfl
      · have here : (Fvapi.Store.entryAt root.state
            (Fvapi.Store.entryId (Fvapi.Store.field filters "hit"))).isNone = false :=
          Bool.eq_false_iff.mpr fun none => here ⟨rfl, none⟩
        simp [collectionMissingTarget, collectionName, here]
      · simp [collectionMissingTarget, collectionName]
    · have known : ∀ e ∈ kept.map toEntryId,
          ∃ entry, entryAt (toState root.state) e = some entry := by
        intro e inside
        obtain ⟨identity, kept, rfl⟩ := List.mem_map.mp inside
        rw [SnapshotCollections.entry_at_exact]
        have there := held identity kept
        cases at' : Fvapi.Store.entryAt root.state identity with
        | none =>
          rw [show Fvapi.Store.entryAt (pinRoot root).state identity = none from at'] at there
          cases there
        | some entry => exact ⟨_, rfl⟩
      have once : (kept.map toEntryId).Nodup := distinct.map toEntryId fun a b different same =>
        different (by simpa using congrArg fromEntryId same)
      have values : kept.map Fvapi.Store.entryValue = (kept.map toEntryId).map entryValue := by
        rw [List.map_map]
        rfl
      simp only [matching, List.mem_cons, List.not_mem_nil, or_false] at matched
      rcases matched with rfl | rfl
      · exact ⟨_, rfl, once, known, values⟩
      · exact ⟨_, rfl, once, known, values⟩

/-! A page without cursors. -/

theorem list_size (state : Fvapi.Store.State) (collection : Collection) (caller : String)
    (filters : Value) (position total : Nat) (items : List Value) (more : Bool) :
    (Fvapi.Json.print (Fvapi.Store.plainPageValue state caller (collectionName collection) filters
      position total items items.getLast? items.length more)).size =
        listSize (toState state) ⟨collection, caller, filters⟩ position total items more := by
  rw [print_size, list_text]
  rfl

/-- A page says where it ends + how many there are in all. -/
theorem page_next {items : List Value} {position limit budget : Nat}
    {size : List Value → Bool → Nat} {page : Page}
    (exact : FvapiSpec.Store.PageExact items position limit budget size page) :
    page = ⟨page.items, if page.next.isSome then some (position + page.items.length) else none,
      items.length⟩ := by
  obtain ⟨-, -, -, -, total, -, -, -, next, -⟩ := exact
  obtain ⟨shown, next', total'⟩ := page
  dsimp only at total next ⊢
  rw [total, next]
  split <;> rfl

theorem no_collection {query : PageQuery} (none' : ∀ collection,
    collectionName collection ≠ query.collection) (data : Fvapi.Store.CandidateData)
    (owner : Option Fvapi.Store.BlobRef) :
    readMembers root data query.caller query.collection query.filter owner hash =
      .error (.semantic .invalid) := by
  unfold readMembers
  rw [ite_eq_left]
  · rfl
  · refine .inr (.inl fun valid => ?_)
    obtain ⟨named, is⟩ := Members.named_collection valid
    refine none' (toCollection named) ?_
    rw [is, ← name_is]
    cases named <;> rfl

theorem lists : FvapiSelf.StoreNative.Lists := by
  intro hash dir limits engine root pin query position owner ground is
  obtain ⟨shown, number, rfl⟩ := viewed is
  have stood := stood ground shown
  obtain ⟨caller, name, filters, limit, budget⟩ := query
  constructor
  · intro collection named plain unowned start small
    dsimp only at named small
    subst named unowned
    have small : budget ≤ Fvapi.Store.maxNumber := small
    have free : Fvapi.Store.purposeOfCollection (collectionName collection) = none := by
      rw [purpose_is, plain]
      rfl
    have unmatched : ¬ matching collection := by
      intro matched
      simp only [matching, List.mem_cons, List.not_mem_nil, or_false] at matched
      rcases matched with rfl | rfl <;> cases plain
    have fit : PageQuery.unfit ⟨caller, collectionName collection, filters, limit, budget⟩ position
        none = false := by
      have start : position ≠ 0 → (collectionName collection == "changes") = false := by
        intro moved
        refine beq_eq_false_iff_ne.mpr fun same => moved (start (name_injective same))
      by_cases moved : position = 0
      · simp [PageQuery.unfit, free, moved, Nat.not_lt.mpr small]
      · simp [PageQuery.unfit, free, start moved, Nat.not_lt.mpr small]
    have list : ReadPin.list hash
        ⟨Fvapi.Store.fixedHex number, engine, pinRoot root, viewBytes root⟩
        ⟨caller, collectionName collection, filters, limit, budget⟩ position none =
        Fvapi.Store.plainPage hash (pinRoot root) (pinRoot root).data caller
          (collectionName collection) filters none position limit budget := by
      unfold ReadPin.list
      simp [free, fit]
    rw [list]
    refine ⟨seen engine root, ?_⟩
    rcases read_own (engine := engine) stood ground.limits [] unmatched caller filters none with
      ⟨cause, refused, found⟩ | ⟨members, items, found, values, read⟩
    · refine ⟨.error (refusal cause), seen_is, .refused refused, ?_⟩
      unfold Fvapi.Store.plainPage
      rw [found]
      rfl
    · rw [ReadPages.plain_page found values]
      by_cases bad : position > items.length ∨ limit = 0 ∨ 1000 < limit ∨ budget = 0
      · refine ⟨.error (.semantic .invalid), seen_is, .controls read ?_, ?_⟩
        · dsimp only
          omega
        · rw [ite_eq_left bad]
          rfl
      · have sizes : (fun (items' : List Value) (more : Bool) =>
            (Fvapi.Json.print (Fvapi.Store.plainPageValue (pinRoot root).state caller
              (collectionName collection) filters position items.length items' items'.getLast?
              items'.length more)).size) =
            listSize (toState root.state) ⟨collection, caller, filters⟩ position items.length := by
          funext items' more
          exact list_size root.state collection caller filters position items.length items' more
        rw [ite_eq_right bad]
        dsimp only
        rw [sizes]
        have exact := Claims.page_exact items position limit budget
          (listSize (toState root.state) ⟨collection, caller, filters⟩ position items.length)
          (by omega) (by omega) (by omega) (by omega)
        refine ⟨.ok _, seen_is, .page read exact, ?_⟩
        show Except.ok _ = Except.ok _
        congr 1
        rw [list_text]
        refine congrArg (listText _ _ _) ?_
        exact (page_next exact).symm
  · intro refused
    dsimp only at refused
    unfold ReadPin.list
    by_cases bad : ((Fvapi.Store.purposeOfCollection name).isSome ||
        PageQuery.unfit ⟨caller, name, filters, limit, budget⟩ position owner) = true
    · exact ite_eq_left bad
    · rw [ite_eq_right bad]
      have none' : ∀ collection, collectionName collection ≠ name := by
        intro collection named
        subst named
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, PageQuery.unfit, purpose_is,
          Option.isSome_map] at bad
        rcases refused collection rfl with purpose | owned | ⟨rfl, moved⟩ | large
        · have := bad.1
          cases is : collectionPurpose collection with
          | none => exact purpose is
          | some _ => rw [is] at this; cases this
        · obtain ⟨reference, rfl⟩ := Option.ne_none_iff_exists'.mp owned
          have free := bad.1
          have other := bad.2.2
          cases collection <;> simp_all [collectionName, collectionPurpose]
        · have := bad.2.1.2
          simp [collectionName, moved] at this
        · exact absurd (show Fvapi.Store.maxNumber < budget from large)
            (of_decide_eq_false bad.2.1.1)
      have gone := no_collection (hash := hash) (root := pinRoot root)
        (query := ⟨caller, name, filters, limit, budget⟩) none' (pinRoot root).data owner
      dsimp only at gone
      unfold Fvapi.Store.plainPage
      dsimp only
      rw [gone]
      rfl

/-! Pages behind which a cursor may stand. -/

theorem zeros_wide : Hex 32 (String.ofList (List.replicate 32 '0')) :=
  (show numeral 0 = String.ofList (List.replicate 32 '0') from by decide) ▸ numeral_hex 0

/-- A page over all values of its collection, in the reviewed words. -/
theorem bound_told {bound : BoundCollection} {items : List Value} {collection : Collection}
    (values : (listOf bound.members).mapM (PageItem.value bound.root hash) = .ok items)
    (named : Fvapi.Store.purposeOfCollection (collectionName collection) =
      some bound.context.purpose)
    (own : Hex 32 bound.context.collectionId) {number : String} (wide : Hex 32 number)
    (position limit budget : Nat) :
    ((limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ maxNumber < budget ∨ items.length < position) ∧
      bound.page hash position limit budget = .error (.semantic .invalid)) ∨
    ∃ page, bound.page hash position limit budget = .ok page ∧ budget ≤ maxNumber ∧
      FvapiSpec.Store.PageExact items position limit budget (cursorSize (toState bound.root.state)
        ⟨collection, bound.context.caller, bound.context.filters⟩ bound.context.instanceId number
        position items.length) (toPage page) := by
  have total : bound.members.size = items.length := by
    rw [ReadPages.size_eq, (ReadPages.mapM_at values).1]
  rw [ReadPages.bound_page values]
  by_cases bad : limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ Fvapi.Store.maxNumber < budget ∨
      items.length < position
  · exact .inl ⟨bad, ite_eq_left bad⟩
  · have small : budget ≤ maxNumber := by
      have : ¬ Fvapi.Store.maxNumber < budget := fun large => bad (.inr (.inr (.inr (.inl large))))
      exact Nat.le_of_not_lt this
    refine .inr ⟨_, ite_eq_right bad, small, ?_⟩
    have sizes : (fun (selected : List Value) (more : Bool) =>
        (Fvapi.Json.print (Fvapi.Store.cursorPageValue bound position selected
          (if more then some (String.ofList (List.replicate 32 '0')) else none))).size) =
        cursorSize (toState bound.root.state) ⟨collection, bound.context.caller,
          bound.context.filters⟩ bound.context.instanceId number position items.length := by
      funext selected more
      rw [print_size, cursor_text (purpose_named named) position selected none, total]
      have handles : ∀ text, (if more then some (String.ofList (List.replicate 32 '0'))
          else none) = some text → Hex 32 text := by
        intro text is
        cases more <;> cases is
        exact zeros_wide
      exact text_width _ _ _ _ _ _ own wide rfl handles handles
    rw [sizes]
    exact Claims.page_exact items position limit budget _ (by omega) (by omega) (by omega)
      (by omega)

/-- What a first page of a collection is found by. -/
theorem first_is {collection : Collection} {purpose : Fvapi.Store.Purpose}
    (named : Fvapi.Store.purposeOfCollection (collectionName collection) = some purpose)
    {caller : String} {filters : Value} {limit budget : Nat} {position : Nat}
    {owner : Option Fvapi.Store.BlobRef}
    (fit : PageQuery.unfit ⟨caller, collectionName collection, filters, limit, budget⟩ position
      owner = false) :
    pin.first hash ⟨caller, collectionName collection, filters, limit, budget⟩ position owner =
      (readMembers pin.root pin.root.data caller (collectionName collection) filters owner
        hash).bind fun members =>
          ((pin.bound caller purpose filters members 1).page hash 0 limit budget).map
            fun page => (pin.bound caller purpose filters members 1, page) := by
  unfold ReadPin.first
  simp only [named, fit, Bool.false_eq_true, ↓reduceIte]
  cases readMembers pin.root pin.root.data caller (collectionName collection) filters owner hash
    with
  | error error => rfl
  | ok members =>
    simp only [Except.bind]
    show ((pin.bound caller purpose filters members 1).page hash 0 limit budget >>= _) = _
    cases (pin.bound caller purpose filters members 1).page hash 0 limit budget <;> rfl

theorem firsts : FvapiSelf.StoreNative.Firsts := by
  intro hash dir limits engine number root pin query position owner ground wide is
  obtain ⟨shown, taken, rfl⟩ := viewed is
  have stood := stood ground shown
  obtain ⟨caller, name, filters, limit, budget⟩ := query
  constructor
  · intro collection named through owned start small
    dsimp only at named small
    subst named start
    have small' : budget ≤ Fvapi.Store.maxNumber := small
    obtain ⟨purpose, is⟩ := Option.ne_none_iff_exists'.mp through
    have found : Fvapi.Store.purposeOfCollection (collectionName collection) =
        some (fromPurpose purpose) := by
      rw [purpose_is, is]
      rfl
    have fit : PageQuery.unfit ⟨caller, collectionName collection, filters, limit, budget⟩ 0
        owner = false := by
      by_cases none' : owner = none
      · subst none'
        simp [PageQuery.unfit, small']
      · have matched := owned none'
        simp only [matching, List.mem_cons, List.not_mem_nil, or_false] at matched
        rcases matched with rfl | rfl <;> simp [PageQuery.unfit, small', collectionName]
    rw [first_is found fit]
    have told : ∀ chosen members items,
        readMembers (pinRoot root) (pinRoot root).data caller (collectionName collection) filters
          owner hash = .ok members →
        (listOf members).mapM (PageItem.value (pinRoot root) hash) = .ok items →
        SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen) (seen engine root)
          ⟨collection, caller, filters⟩ (.ok items) →
        ∃ result, PageRead (SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen)
            (seen engine root) ⟨collection, caller, filters⟩) 0 limit budget
            (cursorSize (toState root.state) ⟨collection, caller, filters⟩ engine number 0)
            result ∧
          (((ReadPin.bound ⟨Fvapi.Store.fixedHex taken, engine, pinRoot root, viewBytes root⟩
            caller (fromPurpose purpose) filters members 1).page hash 0 limit budget).map
              fun page => (ReadPin.bound ⟨Fvapi.Store.fixedHex taken, engine, pinRoot root,
                viewBytes root⟩ caller (fromPurpose purpose) filters members 1, page)).map
                (fun opened => toPage opened.2) = result := by
      intro chosen members items _ values read
      rcases bound_told (bound := ReadPin.bound ⟨Fvapi.Store.fixedHex taken, engine, pinRoot root,
          viewBytes root⟩ caller (fromPurpose purpose) filters members 1) values found
          (by rw [ReadPin.bound, numeral_is]; exact numeral_hex 1) wide 0 limit budget with
        ⟨bad, page⟩ | ⟨page, made, -, exact⟩
      · refine ⟨.error (.semantic .invalid), .controls read (by omega), ?_⟩
        rw [page]
        rfl
      · refine ⟨.ok (toPage page), .page read exact, ?_⟩
        rw [made]
        rfl
    by_cases matched : matching collection
    · cases gone : readMembers (pinRoot root) (pinRoot root).data caller
          (collectionName collection) filters owner hash with
      | error error => exact .inr ⟨matched, error, rfl⟩
      | ok members =>
        obtain ⟨chosen, items, values, read⟩ := read_matched (engine := engine) stood
          ground.limits matched gone
        obtain ⟨result, page, is⟩ := told chosen members items gone values read
        exact .inl ⟨chosen, seen engine root, result, seen_is, page, is⟩
    · refine .inl ⟨[], seen engine root, ?_⟩
      rcases read_own (engine := engine) stood ground.limits [] matched caller filters owner with
        ⟨cause, refused, gone⟩ | ⟨members, items, gone, values, read⟩
      · refine ⟨.error (refusal cause), seen_is, .refused refused, ?_⟩
        rw [show readMembers _ _ _ _ _ _ _ = _ from gone]
        rfl
      · obtain ⟨result, page, is⟩ := told [] members items gone values read
        refine ⟨result, seen_is, page, ?_⟩
        rw [show readMembers _ _ _ _ _ _ _ = _ from gone]
        exact is
  · intro refused
    dsimp only at refused
    unfold ReadPin.first
    cases found : Fvapi.Store.purposeOfCollection name with
    | none => rfl
    | some purpose =>
      have bad : PageQuery.unfit ⟨caller, name, filters, limit, budget⟩ position owner = true := by
        have named : ∃ collection, collectionName collection = name := by
          unfold Fvapi.Store.purposeOfCollection at found
          split at found
          · exact ⟨.catalog, rfl⟩
          · exact ⟨.rows, rfl⟩
          · exact ⟨.answers, rfl⟩
          · exact ⟨.otherMatches, rfl⟩
          · exact ⟨.keyMatches, rfl⟩
          · exact ⟨.attempts, rfl⟩
          · cases found
        obtain ⟨collection, rfl⟩ := named
        have through : (collectionPurpose collection).isSome = true := by
          have := congrArg Option.isSome found
          rwa [purpose_is, Option.isSome_map] at this
        rcases refused collection rfl with none' | ⟨owned, unmatched⟩ | moved | large
        · rw [none'] at through
          cases through
        · obtain ⟨reference, rfl⟩ := Option.ne_none_iff_exists'.mp owned
          cases collection <;>
            simp_all [PageQuery.unfit, collectionName, matching, collectionPurpose]
        · simp [PageQuery.unfit, found, moved]
        · have large : Fvapi.Store.maxNumber < budget := large
          simp [PageQuery.unfit, large]
      simp only [bad, ↓reduceIte]
      rfl

end FvapiProof.Store.ReadLists
