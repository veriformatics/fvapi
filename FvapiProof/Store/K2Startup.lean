import FvapiProof.Store.K2Seal
import FvapiProof.Store.SurfaceCheckpoint

/-! Store walks SW-K2 (startup seed): both startup routes seed each kind's sidecar from its
selected checkpoint's covered partition (`IndexChunks.ofCovered`: the covered index sliced by the
chunk directory's block counts), then replay the edits after its covered prefix. This file, part 1:
`ofCovered` on an ascending item list whose block counts sum to its length (each 1–1,024, at most
one under 512) is a well-shaped sidecar projecting to that list. -/
open private Fvapi.Store.Startup.chunkOccupancy Fvapi.Store.Startup.view Fvapi.Store.Startup.graph
  Fvapi.Store.Startup.required Fvapi.Store.Startup.history Fvapi.Store.Startup.record
  Fvapi.Store.Startup.reconstruct Fvapi.Store.Startup.sidecars from Fvapi.Store.Startup

namespace FvapiProof.Store.K2Startup

open Fvapi.Store Std FvapiProof.Store.K2Tree FvapiProof.Store.K2Parts FvapiProof.Store.K2Index
  FvapiProof.Store.K2Seal

section Covered

/-- The parts `ofCovered` builds: each block's slice at its canonical bound (the first at `[]`). -/
def coveredEntries : Bool → List IndexItem → List Block → Entries IndexPart
  | _, _, [] => []
  | first, items, block :: rest =>
    (partBound first (items.take block.range.count),
      ⟨items.take block.range.count, some block.ref⟩) ::
      coveredEntries false (items.drop block.range.count) rest

theorem take_cons_of_pos {items : List IndexItem} {count : Nat} (pos : 0 < count)
    (enough : count ≤ items.length) :
    ∃ y ys rest, items = y :: rest ∧ items.take count = y :: ys := by
  cases items with
  | nil => simp at enough; omega
  | cons y rest =>
    obtain ⟨c, rfl⟩ : ∃ c, count = c + 1 := ⟨count - 1, by omega⟩
    exact ⟨y, rest.take c, rest, rfl, rfl⟩

theorem go_toList : ∀ (blocks : List Block) (first : Bool) (items : List IndexItem)
    (acc : IndexChunks),
    (first = true → acc.parts.toList = []) →
    (∀ e ∈ acc.parts.toList, ∀ x ∈ items, keyCompare e.1 (indexKey x) = .lt) →
    ItemsAscending items → (blocks.map fun b => b.range.count).sum ≤ items.length →
    (∀ b ∈ blocks, 0 < b.range.count) →
    (IndexChunks.ofCovered.go blocks first items acc).parts.toList =
      acc.parts.toList ++ coveredEntries first items blocks
  | [], _, _, acc, _, _, _, _, _ => by
    simp [IndexChunks.ofCovered.go, coveredEntries]
  | block :: rest, first, items, acc, fresh, below, asc, enough, positive => by
    have pos := positive block (List.mem_cons_self ..)
    have enoughHere : block.range.count ≤ items.length := by
      simp only [List.map_cons, List.sum_cons] at enough
      omega
    obtain ⟨y, ys, tail, itemsIs, partIs⟩ := take_cons_of_pos pos enoughHere
    have boundAbove : ∀ e ∈ acc.parts.toList,
        keyCompare e.1 (partBound first (items.take block.range.count)) = .lt := by
      intro e member
      cases first with
      | true =>
        rw [fresh rfl] at member
        simp at member
      | false =>
        have boundIs : partBound false (items.take block.range.count) = indexKey y := by
          simp [partBound, partIs]
        rw [boundIs]
        exact below e member y (by rw [itemsIs]; exact List.mem_cons_self ..)
    have inserted : (acc.parts.insert (partBound first (items.take block.range.count))
        ⟨items.take block.range.count, some block.ref⟩).toList =
        acc.parts.toList ++ [(partBound first (items.take block.range.count),
          ⟨items.take block.range.count, some block.ref⟩)] := by
      have between := insert_between (t := acc.parts) (pre := acc.parts.toList) (suf := [])
        (k := partBound first (items.take block.range.count))
        (v := (⟨items.take block.range.count, some block.ref⟩ : IndexPart)) (by simp) boundAbove
        (by simp)
      simpa using between
    have dropBelow : ∀ x ∈ items.drop block.range.count,
        keyCompare (partBound first (items.take block.range.count)) (indexKey x) = .lt := by
      intro x member
      have xIn : x ∈ tail := by
        rw [itemsIs] at member
        obtain ⟨c, hc⟩ : ∃ c, block.range.count = c + 1 := ⟨block.range.count - 1, by omega⟩
        rw [hc, List.drop_succ_cons] at member
        exact List.mem_of_mem_drop member
      cases first with
      | true =>
        obtain ⟨a, as, keyIs⟩ := List.exists_cons_of_ne_nil (indexKey_ne_nil x)
        simp only [partBound, ↓reduceIte, keyIs]
        rfl
      | false =>
        have boundIs : partBound false (items.take block.range.count) = indexKey y := by
          simp [partBound, partIs]
        rw [boundIs]
        rw [itemsIs] at asc
        exact (List.pairwise_cons.mp asc).1 x xIn
    have restCall := go_toList rest false (items.drop block.range.count)
      { parts := acc.parts.insert (partBound first (items.take block.range.count))
          ⟨items.take block.range.count, some block.ref⟩
        short := if (items.take block.range.count).length < 512 then
          some (partBound first (items.take block.range.count)) else acc.short }
      (fun bad => absurd bad (by simp))
      (by
        intro e member x xIn
        simp only [inserted, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · exact below e old x (List.mem_of_mem_drop xIn)
        · exact dropBelow x xIn)
      (asc.sublist (List.drop_sublist _ _))
      (by
        simp only [List.map_cons, List.sum_cons, List.length_drop] at enough ⊢
        omega)
      (fun b member => positive b (List.mem_cons_of_mem _ member))
    simp only [IndexChunks.ofCovered.go]
    rw [restCall]
    simp only [inserted, coveredEntries, List.append_assoc, List.singleton_append]

theorem go_short : ∀ (blocks : List Block) (first : Bool) (items : List IndexItem)
    (acc : IndexChunks),
    (first = true → acc.parts.toList = []) →
    (∀ e ∈ acc.parts.toList, ∀ x ∈ items, keyCompare e.1 (indexKey x) = .lt) →
    ItemsAscending items → (blocks.map fun b => b.range.count).sum ≤ items.length →
    (∀ b ∈ blocks, 0 < b.range.count) →
    ShortOf acc.parts.toList acc.short →
    ((acc.parts.toList ++ coveredEntries first items blocks).filter
      fun e => decide (e.2.items.length < 512)).length ≤ 1 →
    ShortOf (acc.parts.toList ++ coveredEntries first items blocks)
      (IndexChunks.ofCovered.go blocks first items acc).short
  | [], _, _, acc, _, _, _, _, _, record, _ => by
    simpa [IndexChunks.ofCovered.go, coveredEntries] using record
  | block :: rest, first, items, acc, fresh, below, asc, enough, positive, record, few => by
    have pos := positive block (List.mem_cons_self ..)
    have enoughHere : block.range.count ≤ items.length := by
      simp only [List.map_cons, List.sum_cons] at enough
      omega
    obtain ⟨y, ys, tail, itemsIs, partIs⟩ := take_cons_of_pos pos enoughHere
    let part : IndexPart := ⟨items.take block.range.count, some block.ref⟩
    let bound := partBound first (items.take block.range.count)
    have boundAbove : ∀ e ∈ acc.parts.toList, keyCompare e.1 bound = .lt := by
      intro e member
      cases first with
      | true =>
        rw [fresh rfl] at member
        simp at member
      | false =>
        have boundIs : partBound false (items.take block.range.count) = indexKey y := by
          simp [partBound, partIs]
        show keyCompare e.1 (partBound false (items.take block.range.count)) = .lt
        rw [boundIs]
        exact below e member y (by rw [itemsIs]; exact List.mem_cons_self ..)
    have inserted : (acc.parts.insert bound part).toList = acc.parts.toList ++ [(bound, part)] := by
      have between := insert_between (t := acc.parts) (pre := acc.parts.toList) (suf := [])
        (k := bound) (v := part) (by simp) boundAbove (by simp)
      simpa using between
    have dropBelow : ∀ x ∈ items.drop block.range.count, keyCompare bound (indexKey x) = .lt := by
      intro x member
      have xIn : x ∈ tail := by
        rw [itemsIs] at member
        obtain ⟨c, hc⟩ : ∃ c, block.range.count = c + 1 := ⟨block.range.count - 1, by omega⟩
        rw [hc, List.drop_succ_cons] at member
        exact List.mem_of_mem_drop member
      cases first with
      | true =>
        obtain ⟨a, as, keyIs⟩ := List.exists_cons_of_ne_nil (indexKey_ne_nil x)
        show keyCompare (partBound true (items.take block.range.count)) (indexKey x) = .lt
        simp only [partBound, ↓reduceIte, keyIs]
        rfl
      | false =>
        have boundIs : partBound false (items.take block.range.count) = indexKey y := by
          simp [partBound, partIs]
        show keyCompare (partBound false (items.take block.range.count)) (indexKey x) = .lt
        rw [boundIs]
        rw [itemsIs] at asc
        exact (List.pairwise_cons.mp asc).1 x xIn
    have combined : acc.parts.toList ++ coveredEntries first items (block :: rest) =
        (acc.parts.toList ++ [(bound, part)]) ++
          coveredEntries false (items.drop block.range.count) rest := by
      simp [coveredEntries, bound, part]
    let acc' : IndexChunks := { parts := acc.parts.insert bound part
                                short := if (items.take block.range.count).length < 512 then
                                  some bound else acc.short }
    have record' : ShortOf acc'.parts.toList acc'.short := by
      show ShortOf (acc.parts.insert bound part).toList
        (if (items.take block.range.count).length < 512 then some bound else acc.short)
      rw [inserted]
      by_cases small : (items.take block.range.count).length < 512
      · simp only [small, ↓reduceIte]
        have free : ∀ e ∈ acc.parts.toList ++ [], ¬ Short e := by
          intro e member eShort
          rw [combined] at few
          have both : e ∈ ((acc.parts.toList ++ [(bound, part)]) ++
              coveredEntries false (items.drop block.range.count) rest).filter
                (fun e => decide (e.2.items.length < 512)) :=
            List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _
              (by simpa using member)), decide_eq_true eShort⟩
          have mine : (bound, part) ∈ ((acc.parts.toList ++ [(bound, part)]) ++
              coveredEntries false (items.drop block.range.count) rest).filter
                (fun e => decide (e.2.items.length < 512)) :=
            List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _
              (List.mem_singleton_self _)), decide_eq_true small⟩
          have same := eq_of_length_le_one few both mine
          have keyLt := boundAbove e (by simpa using member)
          rw [same] at keyLt
          exact absurd keyLt (keyLt_irrefl _)
        exact shortOf_single (A := acc.parts.toList) (B := []) free small
      · simp only [small, ↓reduceIte]
        have extended := shortOf_insert (A := acc.parts.toList) (B := []) (x := (bound, part))
          (by simpa using record) small
        simpa using extended
    have restCall := go_short rest false (items.drop block.range.count) acc'
      (fun bad => absurd bad (by simp))
      (by
        intro e member x xIn
        simp only [acc', inserted, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · exact below e old x (List.mem_of_mem_drop xIn)
        · exact dropBelow x xIn)
      (asc.sublist (List.drop_sublist _ _))
      (by
        simp only [List.map_cons, List.sum_cons, List.length_drop] at enough ⊢
        omega)
      (fun b member => positive b (List.mem_cons_of_mem _ member)) record'
      (by
        show (((acc.parts.insert bound part).toList ++
          coveredEntries false (items.drop block.range.count) rest).filter
            (fun e => decide (e.2.items.length < 512))).length ≤ 1
        rw [inserted, ← combined]
        exact few)
    rw [combined]
    show ShortOf ((acc.parts.toList ++ [(bound, part)]) ++
      coveredEntries false (items.drop block.range.count) rest)
      (IndexChunks.ofCovered.go rest false (items.drop block.range.count) acc').short
    have listIs : acc'.parts.toList = acc.parts.toList ++ [(bound, part)] := inserted
    rw [← listIs]
    exact restCall

theorem coveredEntries_flatten : ∀ (first : Bool) (items : List IndexItem) (blocks : List Block),
    (blocks.map fun b => b.range.count).sum = items.length →
    (coveredEntries first items blocks).flatMap (fun e => e.2.items) = items
  | _, items, [], sum => by
    simp only [List.map_nil, List.sum_nil] at sum
    simp [coveredEntries, List.eq_nil_of_length_eq_zero sum.symm]
  | first, items, block :: rest, sum => by
    simp only [coveredEntries, List.flatMap_cons]
    rw [coveredEntries_flatten false (items.drop block.range.count) rest (by
      simp only [List.map_cons, List.sum_cons, List.length_drop] at sum ⊢
      omega)]
    exact List.take_append_drop _ _

theorem coveredEntries_lengths : ∀ (first : Bool) (items : List IndexItem) (blocks : List Block),
    (blocks.map fun b => b.range.count).sum = items.length →
    (coveredEntries first items blocks).map (fun e => e.2.items.length) =
      blocks.map fun b => b.range.count
  | _, _, [], _ => rfl
  | first, items, block :: rest, sum => by
    have enough : block.range.count ≤ items.length := by
      simp only [List.map_cons, List.sum_cons] at sum
      omega
    simp only [coveredEntries, List.map_cons, List.length_take]
    rw [coveredEntries_lengths false (items.drop block.range.count) rest (by
      simp only [List.map_cons, List.sum_cons, List.length_drop] at sum ⊢
      omega)]
    simp [Nat.min_eq_left enough]

theorem coveredEntries_canon : ∀ (items : List IndexItem) (blocks : List Block),
    (blocks.map fun b => b.range.count).sum = items.length → (∀ b ∈ blocks, 0 < b.range.count) →
    ∀ e ∈ coveredEntries false items blocks, Canon e
  | _, [], _, _, e, member => by simp [coveredEntries] at member
  | items, block :: rest, sum, positive, e, member => by
    simp only [coveredEntries, List.mem_cons] at member
    rcases member with same | inside
    · have pos := positive block (List.mem_cons_self ..)
      have enough : block.range.count ≤ items.length := by
        simp only [List.map_cons, List.sum_cons] at sum
        omega
      obtain ⟨y, ys, tail, -, partIs⟩ := take_cons_of_pos pos enough
      rw [same]
      exact canon_partBound (by rw [partIs]; simp) (some block.ref)
    · exact coveredEntries_canon (items.drop block.range.count) rest (by
        simp only [List.map_cons, List.sum_cons, List.length_drop] at sum ⊢
        omega) (fun b m => positive b (List.mem_cons_of_mem _ m)) e inside

/-- `ofCovered` over an ascending list whose block counts sum to its length (each 1–1,024, at most
one under 512) = a well-shaped sidecar projecting to that list (every part clean). -/
theorem ofCovered_exact {items : List IndexItem} {blocks : List Block} (asc : ItemsAscending items)
    (counts : (blocks.map fun b => b.range.count).sum = items.length)
    (sized : ∀ b ∈ blocks, 0 < b.range.count ∧ b.range.count ≤ 1024)
    (occupancy : (blocks.filter fun b => decide (b.range.count < 512)).length ≤ 1) :
    Shape (IndexChunks.ofCovered items blocks) ∧
      (IndexChunks.ofCovered items blocks).flatten = items := by
  have positive : ∀ b ∈ blocks, 0 < b.range.count := fun b m => (sized b m).1
  have emptyParts : (({} : IndexChunks)).parts.toList = [] := empty_toList
  have listIs : (IndexChunks.ofCovered items blocks).parts.toList =
      coveredEntries true items blocks := by
    have built := go_toList blocks true items {} (fun _ => emptyParts) (by simp [emptyParts]) asc
      (by omega) positive
    simpa [IndexChunks.ofCovered, emptyParts] using built
  have lengths := coveredEntries_lengths true items blocks counts
  have flat : (IndexChunks.ofCovered items blocks).flatten = items := by
    rw [flatten_of_toList listIs]
    exact coveredEntries_flatten true items blocks counts
  have sizes : ∀ e ∈ (IndexChunks.ofCovered items blocks).parts.toList,
      e.2.items ≠ [] ∧ e.2.items.length ≤ 1024 := by
    rw [listIs]
    intro e member
    have lenIn : e.2.items.length ∈ blocks.map (fun b => b.range.count) := by
      rw [← lengths]
      exact List.mem_map.mpr ⟨e, member, rfl⟩
    obtain ⟨b, bIn, bIs⟩ := List.mem_map.mp lenIn
    have bounds := sized b bIn
    refine ⟨fun empty => ?_, by omega⟩
    rw [empty] at bIs
    simp only [List.length_nil] at bIs
    omega
  have bounds : CanonicalBounds (IndexChunks.ofCovered items blocks).parts.toList := by
    rw [listIs]
    cases blocks with
    | nil => simp [coveredEntries, CanonicalBounds]
    | cons b rest =>
      rw [canonical_iff]
      refine ⟨by simp [coveredEntries, partBound], fun e member => ?_⟩
      simp only [coveredEntries, List.tail_cons] at member
      exact coveredEntries_canon _ rest (by
        simp only [List.map_cons, List.sum_cons, List.length_drop] at counts ⊢
        omega) (fun c m => positive c (List.mem_cons_of_mem _ m)) e member
  have few : ((coveredEntries true items blocks).filter
      fun e => decide (e.2.items.length < 512)).length ≤ 1 := by
    have eq1 : ((coveredEntries true items blocks).filter
        fun e => decide (e.2.items.length < 512)).length =
        (((coveredEntries true items blocks).map fun e => e.2.items.length).filter
          fun n => decide (n < 512)).length := by
      simp only [List.filter_map, List.length_map, Function.comp_def]
    have eq2 : ((blocks.map fun b => b.range.count).filter fun n => decide (n < 512)).length =
        (blocks.filter fun b => decide (b.range.count < 512)).length := by
      simp only [List.filter_map, List.length_map, Function.comp_def]
    rw [eq1, lengths, eq2]
    exact occupancy
  have record : ShortOf (IndexChunks.ofCovered items blocks).parts.toList
      (IndexChunks.ofCovered items blocks).short := by
    have built := go_short blocks true items {} (fun _ => emptyParts) (by simp [emptyParts]) asc
      (by omega) positive (by rw [emptyParts]; exact shortOf_none (by simp))
      (by simpa [emptyParts] using few)
    rw [listIs]
    simpa [IndexChunks.ofCovered, emptyParts] using built
  exact ⟨shape_of_layout ⟨sizes, bounds, by rw [flat]; exact asc⟩ record, flat⟩

#print axioms ofCovered_exact

end Covered

section Blocks

/-- A record schema's required field is present and denotes. -/
theorem required_present {fields : List Field} {v : Fvapi.Json.Value} {name : String}
    {schema : Schema} (shape : Denotes (.record fields) v)
    (included : (name, true, schema) ∈ fields) :
    ∃ c, member v name = some c ∧ Denotes schema c := by
  cases v with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj ms =>
    have listed := shape.2.2
    clear shape
    induction fields with
    | nil => cases included
    | cons head rest ih =>
      simp only [FieldsDenote] at listed
      rcases List.mem_cons.mp included with same | later
      · subst same
        cases found : member (.obj ms) name with
        | none => simp [found] at listed
        | some c =>
          simp only [found] at listed
          exact ⟨c, rfl, listed.1⟩
      · exact ih later listed.2

theorem items_bounds_of {name : String} {p : Fvapi.Json.Value} {schema : Schema}
    (shape : Denotes (payload [required "index" (literal name),
      required "items" (.array 1 1024 schema)]) p) :
    1 ≤ (arrayAt p "items").length ∧ (arrayAt p "items").length ≤ 1024 := by
  obtain ⟨c, found, items⟩ := required_present (name := "items") (schema := .array 1 1024 schema)
    shape (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  cases c
  case arr xs =>
    have atIs : arrayAt p "items" = xs := by
      unfold arrayAt
      rw [found]
    rw [atIs]
    exact ⟨items.1, items.2.1⟩
  all_goals simp [Denotes] at items

/-- E-A56 P21 v2: an admissible chunk holds 1–1,024 items. -/
theorem chunk_items_bounds {p : Fvapi.Json.Value} (admissible : PayloadAdmissible .indexChunk p) :
    1 ≤ (arrayAt p "items").length ∧ (arrayAt p "items").length ≤ 1024 := by
  have shape := admissible.1
  simp only [payloadSchema, chunkPayload, indexNames, List.map, Denotes, BranchDenotes] at shape
  rcases shape with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact items_bounds_of h
    | cases h

theorem leafBlock_checkpoint {kind : IndexKind} {v : Fvapi.Json.Value} {block : Block}
    (parsed : leafBlock? (.checkpoint kind) v = some block) : block.ref.kind = .indexChunk := by
  unfold leafBlock? at parsed
  obtain ⟨x, -, chosen⟩ := Option.bind_eq_some_iff.mp parsed
  cases x with
  | blob b => cases chosen
  | record ref =>
    dsimp only at chosen
    split at chosen
    · rename_i kindIs
      simp only [Option.some.injEq] at chosen
      subst chosen
      exact kindIs
    · cases chosen

/-- Every block of a directory `directoryAt?` accepts is stored (its record admissible, its item
count = the block count) and parsed from a leaf edge. -/
theorem directoryAt_blocks (fuel : Nat) (world : World) (stream : Stream)
    (reference : RecordRef .historyNode) (directory : Directory)
    (accepted : directoryAt? fuel world stream reference = some directory) :
    ∀ block ∈ directory.flatten, blockStored world stream block = true ∧
      ∃ v, leafBlock? stream v = some block := by
  induction fuel generalizing reference directory with
  | zero => simp [directoryAt?] at accepted
  | succ fuel ih =>
    cases found : world.records reference.erase with
    | none => simp [directoryAt?, found] at accepted
    | some payload =>
      by_cases schema : PayloadAdmissible .historyNode payload
      · by_cases same : field payload "stream" = streamValue stream
        · by_cases zero : numberAt payload "level" = 0
          · cases parsed : (arrayAt payload "children").mapM (leafBlock? stream) with
            | none =>
              simp only [directoryAt?, found, bind, Option.bind, schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, ite_true, parsed,
                reduceCtorEq] at accepted
            | some blocks =>
              simp only [directoryAt?, found, bind, Option.bind, schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, ite_true, parsed] at accepted
              have result : blocks.all (blockStored world stream) = true ∧
                  directoryValid (.leaf reference stream (rangeOf payload) blocks) = true ∧
                  nodeMatches (.leaf reference stream (rangeOf payload) blocks) payload = true ∧
                  Directory.leaf reference stream (rangeOf payload) blocks = directory := by
                simpa only [Option.ite_none_right_eq_some, Bool.and_eq_true,
                  Option.some.injEq, and_assoc] using accepted
              obtain ⟨checked, -, -, identity⟩ := result
              subst directory
              intro block member
              simp only [Directory.flatten] at member
              refine ⟨List.all_eq_true.mp checked block member, ?_⟩
              obtain ⟨v, -, decoded⟩ := FvapiProof.Store.Formats.mapM_member_exact _ _ blocks
                parsed block member
              exact ⟨v, decoded⟩
          · cases parsed : (arrayAt payload "children").mapM (fun edge =>
                (historyRef? (field edge "object")).bind fun child =>
                  directoryAt? fuel world stream child) with
            | none =>
              simp only [Option.bind] at parsed
              simp only [directoryAt?, found, bind, Option.bind, schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, parsed, reduceCtorEq] at accepted
            | some children =>
              simp only [Option.bind] at parsed
              simp only [directoryAt?, found, bind, Option.bind, schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, parsed] at accepted
              have result : directoryValid (.branch reference stream (rangeOf payload)
                    (numberAt payload "level") (numberAt payload "blocks") children) = true ∧
                  nodeMatches (.branch reference stream (rangeOf payload)
                    (numberAt payload "level") (numberAt payload "blocks") children) payload =
                    true ∧
                  Directory.branch reference stream (rangeOf payload) (numberAt payload "level")
                    (numberAt payload "blocks") children = directory := by
                simpa only [Option.ite_none_right_eq_some, Bool.and_eq_true,
                  Option.some.injEq, and_assoc] using accepted
              obtain ⟨-, -, identity⟩ := result
              subst directory
              intro block member
              simp only [Directory.flatten, List.mem_flatMap] at member
              obtain ⟨child, childIn, inside⟩ := member
              obtain ⟨edge, _, decoded⟩ := FvapiProof.Store.Formats.mapM_member_exact _ _
                children parsed child childIn
              obtain ⟨childRef, _, childAccepted⟩ := Option.bind_eq_some_iff.mp decoded
              exact ih childRef child childAccepted block inside
        · simp [directoryAt?, found, schema, same] at accepted
      · simp [directoryAt?, found, schema] at accepted

#print axioms directoryAt_blocks

end Blocks

section Restricted

/-- A restricted state's entries, revisions and origins are prefixes of the state's. -/
theorem grows_restrict (state : State) (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (covered : Nat) : Grows (restrict state covered) state := by
  have authority := valid.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨count, prefixIs⟩ := FvapiProof.Store.Model.restrictEntriesPrefix _ authority covered
    rw [← FvapiProof.Store.Model.restrictExact] at prefixIs
    simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq, ← List.map_take]
      at prefixIs
    have back := congrArg (List.map FvapiSpec.StoreModel.fromEntry) prefixIs
    simp only [List.map_map, Function.comp_def, FvapiSpec.StoreModel.entryRoundTrip] at back
    simp only [List.map_id'] at back
    rw [back]
    exact List.take_prefix _ _
  · obtain ⟨count, prefixIs⟩ := FvapiProof.Store.Model.restrictRowsPrefix _ authority covered
    rw [← FvapiProof.Store.Model.restrictExact] at prefixIs
    simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq, ← List.map_take]
      at prefixIs
    have back := congrArg (List.map FvapiSpec.StoreModel.fromRow) prefixIs
    simp only [List.map_map, Function.comp_def, FvapiSpec.StoreModel.rowRoundTrip] at back
    simp only [List.map_id'] at back
    rw [back]
    exact List.take_prefix _ _
  · obtain ⟨count, prefixIs⟩ := FvapiProof.Store.Model.restrictOriginsPrefix _ authority covered
    rw [← FvapiProof.Store.Model.restrictExact] at prefixIs
    simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq, ← List.map_take]
      at prefixIs
    have back := congrArg (List.map FvapiSpec.StoreModel.fromOrigin) prefixIs
    simp only [List.map_map, Function.comp_def, FvapiSpec.StoreModel.originRoundTrip] at back
    simp only [List.map_id'] at back
    rw [back]
    exact List.take_prefix _ _

/-- Any spec `IndexExact` of a frozen `index` makes it ascend in `keyCompare`. -/
theorem index_ascending_of {s : State} {kind : IndexKind} {S : FvapiSpec.Store.State}
    (exact : FvapiSpec.Store.IndexExact S (FvapiSpec.StoreModel.toIndexKind kind)
      ((index s kind).map FvapiSpec.StoreModel.toIndexItem)) : ItemsAscending (index s kind) := by
  have sorted := List.pairwise_map.mp exact.2.1
  refine sorted.imp_of_mem ?_
  intro a b ma mb less
  have prodLess := (FvapiProof.Store.Model.indexKeyLessExact a b).mpr less
  exact keyCompare_lt (sort_of_kind ((candidates_kind s kind a ((mem_index s kind a).mp ma)).trans
    (candidates_kind s kind b ((mem_index s kind b).mp mb)).symm)) prodLess

theorem restricted_ascending (state : State) (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (covered : Nat) (kind : IndexKind) : ItemsAscending (index (restrict state covered) kind) :=
  index_ascending_of (FvapiProof.Store.Model.restrictIndexOfOpenMiss state valid covered kind
    (FvapiProof.Store.Model.restrictOpenMissUnique _ valid covered))

#print axioms grows_restrict
#print axioms restricted_ascending

end Restricted

section Seed

theorem history_spec {state : State} {world : World} {head : Fvapi.Json.Value} {stream : Stream}
    {items : List Fvapi.Json.Value} {selected : Head}
    (ran : Fvapi.Store.Startup.history state world head stream items = .ok selected) :
    historyHead? state world head stream = some selected ∧
      selected.root.toList.flatMap (fun d => d.flatten.flatMap (blockItems world)) = items := by
  unfold Fvapi.Store.Startup.history at ran
  cases found : historyHead? state world head stream with
  | none =>
    rw [found] at ran
    cases ran
  | some decoded =>
    rw [found] at ran
    obtain ⟨value, requiredAt, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok (show
      (Fvapi.Store.Startup.required (some decoded) >>= fun selected =>
        (if selected.root.toList.flatMap (fun d => d.flatten.flatMap (blockItems world)) = items
         then pure selected else Fvapi.Store.Startup.graph : Except ReadError Head)) =
        .ok selected from ran)
    simp only [Fvapi.Store.Startup.required, Except.ok.injEq] at requiredAt
    subst requiredAt
    split at ran
    · rename_i same
      simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact ⟨rfl, same⟩
    · cases ran

/-- A selected head is empty, or its root = the directory read at its root reference. -/
theorem historyHead_root {state : State} {world : World} {head : Fvapi.Json.Value}
    {stream : Stream} {selected : Head}
    (accepted : historyHead? state world head stream = some selected) :
    selected.root = none ∨ (¬ numberAt head "count" = 0 ∧ ∃ reference directory,
      historyRef? (field head "root") = some reference ∧
      directoryAt? 6 world stream reference = some directory ∧ selected.root = some directory) := by
  by_cases headLocal : HeadLocal head
  · by_cases zero : numberAt head "count" = 0
    · have identity : (⟨stream, 0, 0, none⟩ : Head) = selected := by
        simpa [historyHead?, headLocal, zero] using accepted
      subst identity
      exact Or.inl rfl
    · cases referenceAt : historyRef? (field head "root") with
      | none => simp [historyHead?, headLocal, zero, referenceAt] at accepted
      | some reference =>
        cases directoryAt : directoryAt? 6 world stream reference with
        | none => simp [historyHead?, headLocal, zero, referenceAt, directoryAt] at accepted
        | some directory =>
          have checks : rootDirectoryValid directory = true ∧
              (field head "root" = refValue directory.ref.erase ∧
               numberAt head "level" = directory.level ∧
               numberAt head "count" = directory.range.count ∧
               numberAt head "blocks" = directory.blocks) ∧
              directory.flatten.all (blockGeneration state world stream) = true ∧
              (⟨stream, directory.range.count, directory.blocks, some directory⟩ : Head) =
                selected := by
            simpa only [historyHead?, headLocal, zero, not_true_eq_false, ite_false,
              referenceAt, directoryAt, bind, Option.bind, Option.ite_none_right_eq_some,
              Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, and_assoc] using accepted
          obtain ⟨-, -, -, identity⟩ := checks
          subst identity
          exact Or.inr ⟨zero, reference, directory, rfl, directoryAt, rfl⟩
  · simp [historyHead?, headLocal] at accepted

theorem chunkOccupancy_spec {world : World} {head : Fvapi.Json.Value} {kind : IndexKind}
    (checked : Fvapi.Store.Startup.chunkOccupancy world head kind = .ok ())
    (nonzero : ¬ numberAt head "count" = 0) {reference : RecordRef .historyNode}
    (refAt : historyRef? (field head "root") = some reference) {directory : Directory}
    (dirAt : directoryAt? 6 world (.checkpoint kind) reference = some directory) :
    (directory.flatten.filter fun block => decide (block.range.count < 512)).length ≤ 1 := by
  unfold Fvapi.Store.Startup.chunkOccupancy at checked
  simp only [nonzero, reduceIte] at checked
  simp only [refAt, dirAt, Fvapi.Store.Startup.required, bind, Except.bind] at checked
  split at checked
  · rename_i occupancy
    exact occupancy
  · simp [Fvapi.Store.Startup.graph] at checked

theorem restrict_zero_index (state : State) (kind : IndexKind) :
    index (restrict state 0) kind = [] := by
  apply index_nil <;> simp [restrict, selectedRoots]

/-- The blocks startup's `sidecars` reads for one kind's view. -/
def seedBlocks (state : State) (world : World) (kind : IndexKind) (view : IndexView) :
    List Block :=
  match view.checkpoint with
  | none => []
  | some reference =>
    match (world.records reference).bind fun payload =>
        historyHead? state world (field payload "chunks") (.checkpoint kind) with
    | some head => head.root.toList.flatMap Directory.flatten
    | none => []

/-- A stored checkpoint block's items count = its block count, within 1–1,024. -/
theorem stored_block {world : World} {kind : IndexKind} {block : Block}
    (stored : blockStored world (.checkpoint kind) block = true)
    (leaf : ∃ v, leafBlock? (.checkpoint kind) v = some block) :
    (blockItems world block).length = block.range.count ∧ 0 < block.range.count ∧
      block.range.count ≤ 1024 := by
  obtain ⟨payload, found, admissible, counted, -⟩ :=
    (FvapiProof.Store.Formats.block_stored_iff world _ block).mp stored
  obtain ⟨v, parsed⟩ := leaf
  have kindIs := leafBlock_checkpoint parsed
  rw [kindIs] at admissible
  have bounds := chunk_items_bounds admissible
  have itemsIs : blockItems world block = arrayAt payload "items" := by
    simp [blockItems, found]
  rw [itemsIs]
  omega

/-- A successful startup `view` validates its seed: the blocks `sidecars` reads count the covered
index exactly, each 1–1,024, at most one under 512. -/
theorem view_seed {limits : Limits} {state : State} {data : CandidateData} {world : World}
    {kind : IndexKind} {value : Fvapi.Json.Value} {v : IndexView}
    (ran : Fvapi.Store.Startup.view limits state data world kind value = .ok v) :
    ((seedBlocks state world kind v).map fun b => b.range.count).sum =
        (index (restrict state v.covered) kind).length ∧
      (∀ b ∈ seedBlocks state world kind v, 0 < b.range.count ∧ b.range.count ≤ 1024) ∧
      ((seedBlocks state world kind v).filter fun b => decide (b.range.count < 512)).length ≤
        1 := by
  unfold Fvapi.Store.Startup.view at ran
  obtain ⟨-, ran⟩ := FvapiProof.Store.StartupSound.guard_ok ran
  cases checkpointAt : member value "checkpoint" with
  | none =>
    simp only [checkpointAt] at ran
    split at ran
    · rename_i zero
      simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      simp only [seedBlocks]
      rw [zero, restrict_zero_index]
      simp
    · simp [Fvapi.Store.Startup.graph] at ran
  | some reference =>
    simp only [checkpointAt] at ran
    obtain ⟨⟨ref, checkpoint⟩, recorded, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
    obtain ⟨-, checkpointFound⟩ := FvapiProof.Store.StartupViews.record_ok recorded
    obtain ⟨-, ran⟩ := FvapiProof.Store.StartupSound.guard_ok ran
    obtain ⟨_, -, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
    obtain ⟨selected, chunksRan, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
    obtain ⟨⟨⟩, occupancyRan, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    obtain ⟨headAt, itemsEq⟩ := history_spec chunksRan
    have blocksIs : seedBlocks state world kind
        ⟨some ref, numberAt value "covered_operation", numberAt value "tail_count",
          numberAt value "tail_bytes"⟩ = selected.root.toList.flatMap Directory.flatten := by
      simp only [seedBlocks, checkpointFound, Option.bind_some, headAt]
    rw [blocksIs]
    rcases historyHead_root headAt with rootNone | ⟨nonzero, r, d, refAt, dirAt, rootIs⟩
    · rw [rootNone] at itemsEq ⊢
      simp only [Option.toList_none, List.flatMap_nil] at itemsEq ⊢
      have empty := List.map_eq_nil_iff.mp itemsEq.symm
      rw [empty]
      simp
    · rw [rootIs] at itemsEq ⊢
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        at itemsEq ⊢
      have blocks := directoryAt_blocks 6 world (.checkpoint kind) r d dirAt
      have facts : ∀ b ∈ d.flatten, (blockItems world b).length = b.range.count ∧
          0 < b.range.count ∧ b.range.count ≤ 1024 := fun b member =>
        stored_block (blocks b member).1 (blocks b member).2
      refine ⟨?_, fun b member => (facts b member).2,
        chunkOccupancy_spec occupancyRan nonzero refAt dirAt⟩
      have lengths := congrArg List.length itemsEq
      rw [List.length_flatMap, List.length_map] at lengths
      rw [← lengths]
      congr 1
      exact List.map_congr_left fun b member => ((facts b member).1).symm

#print axioms view_seed

end Seed

section Startup

/-- The startup views loop: each kind's view result is the view the root keeps for it. -/
theorem views_loop {view : IndexKind → Except ReadError IndexView}
    {f : IndexKind → IndexViews → Except ReadError (ForInStep IndexViews)}
    (step : ∀ k acc out, f k acc = .ok out → ∃ v, view k = .ok v ∧ out = .yield (acc.set k v)) :
    ∀ (ks : List IndexKind) (acc out : IndexViews), ks.Nodup → forIn ks acc f = .ok out →
      (∀ k ∈ ks, view k = .ok (out.get k)) ∧ ∀ k, k ∉ ks → out.get k = acc.get k
  | [], acc, out, _, ran => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨fun k member => by simp at member, fun _ _ => rfl⟩
  | k :: ks, acc, out, nodup, ran => by
    rw [List.forIn_cons] at ran
    obtain ⟨stepped, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨v, viewAt, rfl⟩ := step k acc stepped first
    obtain ⟨notIn, rest⟩ := List.nodup_cons.mp nodup
    obtain ⟨inside, outside⟩ := views_loop step ks (acc.set k v) out rest ran
    refine ⟨fun k' member => ?_, fun k' notMember => ?_⟩
    · rcases List.mem_cons.mp member with same | later
      · rw [same, outside k notIn, FvapiProof.Store.TierB.IndexViews.get_set_self]
        exact viewAt
      · exact inside k' later
    · have ne : k' ≠ k := fun same => notMember (same ▸ List.mem_cons_self ..)
      have notRest : k' ∉ ks := fun member => notMember (List.mem_cons_of_mem _ member)
      rw [outside k' notRest, FvapiProof.Store.TierB.IndexViews.get_set_ne _ _ ne]

/-- `reconstruct` installs the seeded sidecars over the views it validated, one per kind. -/
theorem reconstruct_chunks {hash : Hash} {limits : Limits} {current generation : Fvapi.Json.Value}
    {root : AnyRecordRef} {cache : ReadCache} {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache
      selected = .ok sealed) :
    sealed.chunks = Fvapi.Store.Startup.sidecars sealed.state (cacheWorld cache)
      sealed.layout.views ∧
    ∀ kind, Fvapi.Store.Startup.view limits sealed.state sealed.data (cacheWorld cache) kind
      (field (field generation "views") (indexName kind)) = .ok (sealed.layout.views.get kind) := by
  open FvapiProof.Store.StartupSound in
  unfold Fvapi.Store.Startup.reconstruct at accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨values, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨initial, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨⟨working, data⟩, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨authority, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨requests, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨answers, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨changes, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨views, viewsAt, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  refine ⟨rfl, ?_⟩
  have looped := views_loop (view := fun kind => Fvapi.Store.Startup.view limits working data
    (cacheWorld cache) kind (field (field generation "views") (indexName kind))) ?step indexKinds
    {} views (by decide) viewsAt
  case step =>
    intro kind acc out stepped
    obtain ⟨view, viewAt, stepped⟩ := bind_ok.mp stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    exact ⟨view, viewAt, stepped.symm⟩
  intro kind
  exact looped.1 kind (FvapiProof.Store.TierB.mem_indexKinds kind)

theorem sidecars_get (state : State) (world : World) (views : IndexViews) (kind : IndexKind) :
    (Fvapi.Store.Startup.sidecars state world views).get kind =
      IndexChunks.ofStartup kind state (views.get kind).covered
        (seedBlocks state world kind (views.get kind)) := by
  cases kind <;> rfl

/-- SW-K2 startup (both routes): the opened root's sidecars are exact for its (valid) state —
each kind = its selected checkpoint's covered partition, then the edits after its covered
prefix. -/
theorem startup_chunks {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads))
    (valid : (FvapiSpec.StoreModel.toState sealed.state).Valid) :
    ChunksExact sealed.chunks sealed.state := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  obtain ⟨chunksIs, viewsAt⟩ := reconstruct_chunks recon
  intro kind
  rw [chunksIs, sidecars_get]
  obtain ⟨counts, sized, occupancy⟩ := view_seed (viewsAt kind)
  obtain ⟨shape, flat⟩ := ofCovered_exact (restricted_ascending sealed.state valid _ kind) counts
    sized occupancy
  exact extend_index kind (grows_restrict sealed.state valid _) (rowFacts_of_valid valid) valid
    shape flat

#print axioms startup_chunks

end Startup

end FvapiProof.Store.K2Startup
