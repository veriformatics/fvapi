import FvapiProof.Lookup.Bounded

/-! The claims of domain `Lookup` (`FvapiSelf/Lookup.lean`). -/
namespace FvapiProof.Lookup.Claims

open Fvapi.Json FvapiSpec.Store FvapiSpec.StoreServe FvapiSpec.Lookup
open Fvapi.Store (SealedRoot)
open FvapiSpec.StoreModel (toKeys toEntryId toState)
open FvapiSpec.StoreReads (Ground Shown)
open FvapiProof.Lookup.Lists (plan_lists root_ranked)
open FvapiProof.Store

theorem finds : FvapiSelf.Lookup.Finds := by
  intro hash dir limits engine root keys ground shown some'
  exact ⟨root_ranked ground shown some', fun other ranked =>
    ranked_unique ranked (root_ranked ground shown some')⟩

theorem tells : FvapiSelf.Lookup.Tells := by
  intro hash dir limits engine root pin ask order made ground is proper orders ran
  have related := plan_lists ground is proper orders ran
  refine ⟨SnapshotLocal.related_mono (fun list _ made has => has.chosen) related,
    fun cursors told => Reply.reply_is related ?_ cursors told⟩
  rw [ranked_unique (orders _ proper.nonempty) (root_ranked ground is.1 proper.nonempty)]
  cases found : root.shelf.lookup ask.keys with
  | nil =>
    obtain ⟨none', -⟩ := plan_miss found ran
    rw [none']
    rfl
  | cons first others =>
    obtain ⟨entry, bytes, list, held, -, -, hit, -⟩ := plan_hit found ran
    rw [hit]
    show some (FvapiSpec.StoreModel.toEntry entry) =
      entryAt (toState root.state) (toEntryId first)
    rw [← Formats.entry_at_exact,
      ← (root_shelves (ReadRoot.stood ground is.1).installed.toRootInv).entry, held]
    rfl

theorem notes : FvapiSelf.Lookup.Notes := by
  intro hash dir limits engine root pin ask order made ground shown proper orders ran
  have stood := ReadRoot.stood ground shown
  have rep := ReadRoot.represented stood ground.limits
  have placed := Record.placed proper rep.2.1.1
  have is := ranked_unique (orders _ proper.nonempty) (root_ranked ground shown proper.nonempty)
  rw [is]
  constructor
  · intro none'
    have found := List.map_eq_nil_iff.mp none'
    obtain ⟨-, sources, command, -⟩ := plan_miss found ran
    rw [command]
    refine ⟨sources, Record.miss_formed placed, fun load address turn content loaded _ => ?_⟩
    exact (miss_at ..).trans (by rw [loaded]; rfl)
  · intro pick others some'
    obtain ⟨first, rest, found, rfl, -⟩ := List.map_eq_cons_iff.mp some'
    obtain ⟨entry, bytes, list, held, wrote, -, -, -, sources, command⟩ := plan_hit found ran
    have there : (toState root.state).entries.find? (·.identity == toEntryId first) =
        some (FvapiSpec.StoreModel.toEntry entry) := by
      show entryAt (toState root.state) (toEntryId first) = _
      rw [← Formats.entry_at_exact, ← (root_shelves stood.installed.toRootInv).entry, held]
      rfl
    have named : entry.identity = first := by
      have same : toEntryId entry.identity = toEntryId first :=
        eq_of_beq (List.find?_some (p := fun entry : Entry =>
        entry.identity == toEntryId first) there)
      simpa only [FvapiSpec.StoreModel.entryIdRoundTrip] using
        congrArg FvapiSpec.StoreModel.fromEntryId same
    subst named
    have command : made.command = hitCommand ask root.state entry.identity
        (Fvapi.Store.refValue ⟨.deliveryReceipt, hash bytes, bytes.size⟩) := command
    rw [command]
    obtain ⟨valid, reference, offered, offers⟩ :=
      Record.offered rep ground.digest proper (List.mem_of_find?_eq_some there) wrote
    refine ⟨_, offered, bytes, there, sources, offers, ?_, fun load address turn content loaded
      receipt => ?_⟩
    · rw [← Formats.ref_value_exact]
      exact Record.hit_formed placed valid rfl reference
    · have issued := receipt offered rfl
      rw [field, hit_issuance, Option.getD_some] at issued
      exact (hit_at ..).trans (by rw [loaded, issued]; rfl)

theorem settled : FvapiSelf.Lookup.Settled := by
  intro hash dir limits engine root pin ask made now address more tape before after objects
    earlier later outcomes outcome ground shown proper ran since settles at_
  have ranked := root_ranked ground shown proper.nonempty
  obtain ⟨final, serves⟩ : ∃ final, Serves _ now address more before objects
      (earlier ++ made.command :: later) tape final outcomes := by
    cases settles with
    | same serves _ => exact ⟨_, serves⟩
    | commits serves _ => exact ⟨_, serves⟩
  obtain ⟨state, left, there, next, rest, effect, before', turn, rfl⟩ := serves_at serves at_
  have grown := (since_grows since).trans (serves_grows before')
  cases turn with
  | done reads _ decision _ =>
    cases decision with
    | effect applied _ _ =>
      cases found : root.shelf.lookup ask.keys with
      | nil =>
        rw [found] at ranked
        obtain ⟨-, -, is, -⟩ := plan_miss found ran
        rw [is] at reads
        obtain ⟨content, rfl⟩ := miss_reads reads
        obtain ⟨count, answer, row, result, answered, rowed⟩ := lookup_decided applied
        exact ⟨state, left, _, answer, row, before', ranked_entries (grown.same count.symm) ranked,
          result, answered, rowed.trans ⟨fun _ => rfl, fun _ => rfl⟩⟩
      | cons first others =>
        rw [found] at ranked
        obtain ⟨entry, bytes, list, -, -, -, -, -, -, is⟩ := plan_hit found ran
        rw [is] at reads
        obtain ⟨content, receipt, rfl⟩ := hit_reads first _ reads
        obtain ⟨count, answer, row, result, answered, rowed⟩ := lookup_decided applied
        exact ⟨state, left, _, answer, row, before', ranked_entries (grown.same count.symm) ranked,
          result, answered, rowed.trans ⟨fun is => (by cases is), fun is => (by cases is)⟩⟩

theorem bounded : FvapiSelf.Lookup.Bounded := by
  intro hash dir limits engine ground
  constructor
  · intro root pin ask made cursors told is proper ran wide row
    have rep := ReadRoot.represented (ReadRoot.stood ground is.1) ground.limits
    have orders : Orders (toState root.state) fun keys =>
        (root.shelf.lookup (FvapiSpec.StoreModel.fromKeys keys)).map toEntryId := by
      intro keys some'
      have ranked := root_ranked ground is.1 (keys := FvapiSpec.StoreModel.fromKeys keys)
        (by rwa [FvapiSpec.StoreModel.keysSpecRoundTrip])
      rwa [FvapiSpec.StoreModel.keysSpecRoundTrip] at ranked
    rw [(tells hash dir limits engine root pin ask _ made ground is proper orders ran).2 cursors
      told, ← Json.Size.printSize_canonical]
    refine Bounded.reply_size rep.2.1.1 proper orders
      (fun entry inside => (Record.entry_kept rep inside).2.1.1) wide fun none' => row ?_
    rw [FvapiSpec.StoreModel.keysRoundTrip, List.map_eq_nil_iff] at none'
    exact (plan_miss none' ran).1
  · intro cell page cells there
    obtain ⟨snapshot, collection, chosen, items, -, -, name, own, read, all⟩ :=
      ReadClaims.pages hash dir limits engine cell ground cells page there
    obtain ⟨-, -, -, text, exact, value, size, -, wide⟩ := all page there rfl
    cases read with
    | ok rep _ denotes =>
      refine ⟨fun found brought budget => ?_, fun catalog budget => ?_⟩
      · obtain ⟨matched, rfl⟩ := own found brought
        obtain ⟨valid, rfl, few, named⟩ := Bounded.found_known rep matched denotes
        obtain ⟨books, marks, kept⟩ := ReadTells.all_kept ground cells
        obtain ⟨bound, booked, -⟩ := kept.told page there
        have number := (kept.opened _ booked).wide
        have place : page.position ≤ maxNumber := by
          have inside := exact.2.2.2.1
          rw [List.length_map] at inside
          exact Nat.le_trans inside few
        have limit := exact.2.1
        have cut := Lists.cut_by_count exact fun m more least => ?_
        · have front := Bounded.front_size (fun identity inside =>
            named identity (List.mem_of_mem_drop inside) : ∀ identity ∈ chosen.drop page.position,
              entryIdValid identity) page.query.limit
          rw [← List.map_drop, ← List.map_take] at cut
          rw [value, ReadCell.text_items, Follow.matches_text, ← Json.Size.printSize_canonical]
          refine ⟨cut, ?_⟩
          have total : text.total = chosen.length := by
            rw [exact.2.2.2.2.1, List.length_map]
          rw [total, cut]
          have := Bounded.matches_size few (((chosen.drop page.position).take
            page.query.limit).map entryValue) (cursor := page.next) fun handle is => wide handle is
          omega
        · refine Nat.le_trans (Lists.page_size rep.2.1.1 ground.engine number valid.1
            (Bounded.filter_bound valid matched) place (by rwa [List.length_map]) _ _) ?_
          rw [← List.map_drop, ← List.map_take]
          have front := Bounded.front_size (fun identity inside =>
            named identity (List.mem_of_mem_drop inside) : ∀ identity ∈ chosen.drop page.position,
              entryIdValid identity) m
          rw [budget]
          show _ ≤ 262144
          omega
      · obtain rfl : collection = .catalog := ReadTexts.name_injective (name.trans catalog)
        obtain ⟨-, members, -, -, known, shown⟩ := denotes
        have less := Bounded.items_size rep known shown
        rw [value, Catalog.catalog_text, ← Json.Size.printSize_canonical]
        rcases Bounded.page_fits exact with empty | one | fits
        · rw [empty]
          exact .inl (Nat.le_trans (Bounded.empty_size
            (rep.2.1.1.2.2.2.2.1 _ (List.mem_of_getElem? (i := 4) rfl))
              fun handle is => wide handle is) (by decide))
        · refine .inr ?_
          rw [Catalog.catalog_entries, List.length_map, List.length_map]
          exact one
        · refine .inl (Nat.le_trans (Bounded.catalog_size
            (query := FvapiSpec.StoreReads.asked page.opening.query .catalog) (engine := engine)
            (number := page.opening.number) (position := page.position)
              fun item inside => less item ?_) ?_)
          · rw [exact.2.2.2.2.2.1] at inside
            exact List.mem_of_mem_drop (List.mem_of_mem_take inside)
          · rw [← value, Json.Size.printSize_canonical, size]
            rw [budget] at fits
            exact fits

end FvapiProof.Lookup.Claims
