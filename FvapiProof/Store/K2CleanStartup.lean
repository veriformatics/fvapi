import FvapiProof.Store.K2Clean
import FvapiProof.Store.K2Startup
import FvapiProof.Store.LiveStartup
import FvapiProof.Store.StartupCurrent
import FvapiProof.Store.StartupEnvelope
import FvapiProof.Store.AdmissionLoans
import FvapiProof.Store.StartupCongruence

/-! Store walks SW-K2 (clean refs at startup): both startup routes seed each kind's covered
partition with refs = the selected checkpoint directory's block refs. Each seeded part is the slice
its block's chunk holds (`go_parts`); each block is a stored index-chunk leaf whose items are the
covered index through the opened root's own bindings (`view_blocks`). -/
open private Fvapi.Store.Startup.chunkOccupancy Fvapi.Store.Startup.view Fvapi.Store.Startup.graph
  Fvapi.Store.Startup.required Fvapi.Store.Startup.history Fvapi.Store.Startup.record
  Fvapi.Store.Startup.reconstruct Fvapi.Store.Startup.sidecars from Fvapi.Store.Startup

namespace FvapiProof.Store.K2CleanStartup

open Fvapi.Store Std FvapiProof.Store.K2Tree FvapiProof.Store.K2Parts FvapiProof.Store.K2Index
  FvapiProof.Store.K2Seal FvapiProof.Store.K2Startup FvapiProof.Store.K2Clean

section Slices

/-- `ofCovered`'s builder: every part it adds is a block's slice (its ref = the block's), the
items each block holds (`g`) = that slice through `f`, given the whole list through `f` = the
blocks' items in order, each block holding its count. -/
theorem go_parts (f : IndexItem → Fvapi.Json.Value) (g : Block → List Fvapi.Json.Value) :
    ∀ (blocks : List Block) (first : Bool) (items : List IndexItem) (acc : IndexChunks),
      items.map f = blocks.flatMap g → (∀ b ∈ blocks, (g b).length = b.range.count) →
      ∀ (k : List KeyAtom) (p : IndexPart),
        (IndexChunks.ofCovered.go blocks first items acc).parts[k]? = some p →
        acc.parts[k]? = some p ∨ ∃ b ∈ blocks, p.ref = some b.ref ∧ g b = p.items.map f ∧
          ∀ x ∈ p.items, x ∈ items
  | [], _, _, acc, _, _, k, p, found => by
    simp only [IndexChunks.ofCovered.go] at found
    exact Or.inl found
  | block :: rest, first, items, acc, mapped, lengths, k, p, found => by
    simp only [IndexChunks.ofCovered.go] at found
    have hlen := lengths block List.mem_cons_self
    rw [List.flatMap_cons] at mapped
    have headIs : g block = (items.take block.range.count).map f := by
      rw [List.map_take, mapped, List.take_left' hlen]
    have tailIs : (items.drop block.range.count).map f = rest.flatMap g := by
      rw [List.map_drop, mapped, List.drop_left' hlen]
    rcases go_parts f g rest false (items.drop block.range.count) _ tailIs
        (fun b member => lengths b (List.mem_cons_of_mem _ member)) k p found with
      inAcc | ⟨b, bIn, refIs, gIs, sub⟩
    · rw [TreeMap.getElem?_insert] at inAcc
      split at inAcc
      · obtain rfl := Option.some.inj inAcc
        exact Or.inr ⟨block, List.mem_cons_self, rfl, headIs,
          fun x member => List.mem_of_mem_take member⟩
      · exact Or.inl inAcc
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ bIn, refIs, gIs,
        fun x member => List.mem_of_mem_drop (sub x member)⟩

/-- Every part of a covered partition is a block's slice. -/
theorem ofCovered_parts {f : IndexItem → Fvapi.Json.Value} {g : Block → List Fvapi.Json.Value}
    {blocks : List Block} {items : List IndexItem} (mapped : items.map f = blocks.flatMap g)
    (lengths : ∀ b ∈ blocks, (g b).length = b.range.count) {k : List KeyAtom} {p : IndexPart}
    (found : (IndexChunks.ofCovered items blocks).parts[k]? = some p) :
    ∃ b ∈ blocks, p.ref = some b.ref ∧ g b = p.items.map f ∧ ∀ x ∈ p.items, x ∈ items := by
  rcases go_parts f g blocks true items {} mapped lengths k p found with empty | sliced
  · simp at empty
  · exact sliced

end Slices

section View

/-- A validated startup view's seed blocks: each a stored index-chunk leaf block of the kind, their
items in order = the covered index through `data`'s bindings. -/
theorem view_blocks {limits : Limits} {state : State} {data : CandidateData} {world : World}
    {kind : IndexKind} {value : Fvapi.Json.Value} {v : IndexView}
    (ran : Fvapi.Store.Startup.view limits state data world kind value = .ok v) :
    (seedBlocks state world kind v).flatMap (blockItems world) =
        (index (restrict state v.covered) kind).map (indexItemValue data.address) ∧
      ∀ b ∈ seedBlocks state world kind v, b.ref.kind = .indexChunk ∧
        blockStored world (.checkpoint kind) b = true ∧
          ∃ (r : RecordRef .historyNode) (d : Directory),
            directoryAt? 6 world (.checkpoint kind) r = some d ∧ b ∈ d.flatten := by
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
    obtain ⟨⟨⟩, -, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    obtain ⟨headAt, itemsEq⟩ := history_spec chunksRan
    have blocksIs : seedBlocks state world kind
        ⟨some ref, numberAt value "covered_operation", numberAt value "tail_count",
          numberAt value "tail_bytes"⟩ = selected.root.toList.flatMap Directory.flatten := by
      simp only [seedBlocks, checkpointFound, Option.bind_some, headAt]
    rw [blocksIs]
    rcases historyHead_root headAt with rootNone | ⟨-, r, d, -, dirAt, rootIs⟩
    · rw [rootNone] at itemsEq ⊢
      simp only [Option.toList_none, List.flatMap_nil] at itemsEq ⊢
      exact ⟨itemsEq, fun b member => by simp at member⟩
    · rw [rootIs] at itemsEq ⊢
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        at itemsEq ⊢
      have blocks := directoryAt_blocks 6 world (.checkpoint kind) r d dirAt
      refine ⟨itemsEq, fun b member => ⟨?_, (blocks b member).1, r, d, dirAt, member⟩⟩
      obtain ⟨w, parsed⟩ := (blocks b member).2
      exact leafBlock_checkpoint parsed

/-- A stored checkpoint block holds its count of items (its chunk's `items`). -/
theorem block_count {world : World} {kind : IndexKind} {block : Block}
    (stored : blockStored world (.checkpoint kind) block = true) :
    (blockItems world block).length = block.range.count := by
  obtain ⟨payload, found, -, counted, -⟩ :=
    (FvapiProof.Store.Formats.block_stored_iff world _ block).mp stored
  have itemsIs : blockItems world block = arrayAt payload "items" := by
    simp [blockItems, found]
  rw [itemsIs]
  exact counted

end View

section Bytes

open FvapiProof.Store.Startup in
/-- A chunk-schema payload: an object over `caller_id` (a string), `index` (the branch's name) and
`items` (an array), nothing else. -/
theorem chunk_members {name : String} {schema : Schema} {p : Fvapi.Json.Value}
    (shape : Denotes (payload [required "index" (literal name),
      required "items" (.array 1 1024 schema)]) p) :
    ∃ ms, p = .obj ms ∧ (∀ kv ∈ ms, kv.1 = "caller_id" ∨ kv.1 = "index" ∨ kv.1 = "items") ∧
      (∃ s, member p "caller_id" = some (.str s)) ∧ member p "index" = some (.str name) ∧
      ∃ xs, member p "items" = some (.arr xs) := by
  cases p with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj ms =>
    refine ⟨ms, rfl, fun kv inside => ?_, ?_, ?_, ?_⟩
    · have listed : kv.1 ∈ ["caller_id", "index", "items"] := shape.2.1 kv inside
      simpa using listed
    · obtain ⟨c, found, denotes⟩ := required_present (name := "caller_id")
        (schema := atom .token) shape (List.mem_cons_self ..)
      cases c <;> simp [Denotes, atom, ScalarDenotes] at denotes
      exact ⟨_, found⟩
    · obtain ⟨c, found, denotes⟩ := required_present (name := "index")
        (schema := literal name) shape (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      cases c <;> simp [Denotes, literal, atom, ScalarDenotes] at denotes
      subst denotes
      exact found
    · obtain ⟨c, found, denotes⟩ := required_present (name := "items")
        (schema := .array 1 1024 schema) shape
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      cases c <;> simp [Denotes] at denotes
      exact ⟨_, found⟩

/-- Any branch of the chunk union: the object over exactly its three members. -/
theorem branch_chunk {p : Fvapi.Json.Value} : ∀ (names : List String),
    BranchDenotes (names.map fun name => payload [required "index" (literal name),
      required "items" (.array 1 1024 (indexItemSchema name))]) p →
    ∃ ms, p = .obj ms ∧ (∀ kv ∈ ms, kv.1 = "caller_id" ∨ kv.1 = "index" ∨ kv.1 = "items") ∧
      (∃ s, member p "caller_id" = some (.str s)) ∧ (∃ s, member p "index" = some (.str s)) ∧
      ∃ xs, member p "items" = some (.arr xs)
  | [], h => by simp [BranchDenotes] at h
  | name :: rest, h => by
    simp only [List.map_cons, BranchDenotes] at h
    rcases h with here | later
    · obtain ⟨ms, isObj, keys, caller, index, items⟩ := chunk_members here
      exact ⟨ms, isObj, keys, caller, ⟨_, index⟩, items⟩
    · exact branch_chunk rest later

/-- An admissible index chunk: the object over exactly its three members. -/
theorem chunk_shape {p : Fvapi.Json.Value} (admissible : PayloadAdmissible .indexChunk p) :
    ∃ ms, p = .obj ms ∧ (∀ kv ∈ ms, kv.1 = "caller_id" ∨ kv.1 = "index" ∨ kv.1 = "items") ∧
      (∃ s, member p "caller_id" = some (.str s)) ∧ (∃ s, member p "index" = some (.str s)) ∧
      ∃ xs, member p "items" = some (.arr xs) := by
  have shape : BranchDenotes (indexNames.map fun name => payload [required "index" (literal name),
      required "items" (.array 1 1024 (indexItemSchema name))]) p := admissible.1
  exact branch_chunk indexNames shape

/-- The literal three-member chunk object. -/
def chunkObject (caller index : String) (items : List Fvapi.Json.Value) : Fvapi.Json.Value :=
  .obj [("caller_id", .str caller), ("index", .str index), ("items", .arr items)]

open FvapiProof.Store.Startup in
/-- Top-level members in strictly ascending key order over the three chunk keys, with these
lookups: the literal object. -/
theorem obj_chunk {ms : List (String × Fvapi.Json.Value)}
    (sorted : (ms.map Prod.fst).Pairwise (· < ·))
    (keys : ∀ kv ∈ ms, kv.1 = "caller_id" ∨ kv.1 = "index" ∨ kv.1 = "items")
    {caller index : String} {items : List Fvapi.Json.Value}
    (c : member (.obj ms) "caller_id" = some (.str caller))
    (i : member (.obj ms) "index" = some (.str index))
    (t : member (.obj ms) "items" = some (.arr items)) :
    Fvapi.Json.Value.obj ms = chunkObject caller index items := by
  have unique : (ms.map Prod.fst).Nodup := sorted.imp String.ne_of_lt
  have pairs : ms.Nodup := (List.pairwise_map.mp sorted).imp fun lt equal =>
    (String.ne_of_lt lt) (congrArg Prod.fst equal)
  let lit : List (String × Fvapi.Json.Value) :=
    [("caller_id", .str caller), ("index", .str index), ("items", .arr items)]
  have litSorted : lit.Pairwise (fun a b => a.1 < b.1) := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ .nil))
    · intro b member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · show "caller_id" < "index"
        decide
      · show "caller_id" < "items"
        decide
    · intro b member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      show "index" < "items"
      decide
    · intro b member
      cases member
  have litNodup : lit.Nodup := litSorted.imp fun lt equal =>
    (String.ne_of_lt lt) (congrArg Prod.fst equal)
  have permutation : ms.Perm lit := (List.perm_ext_iff_of_nodup pairs litNodup).mpr (by
    intro item
    constructor
    · intro present
      have found := FvapiProof.Store.Formats.member_of_mem ms unique item present
      rw [FvapiProof.Store.Formats.member_equal] at found
      rcases keys item present with k | k | k
      · rw [k, c] at found
        obtain ⟨name, value⟩ := item
        simp only at k found
        subst k
        obtain rfl := (Option.some.inj found).symm
        simp [lit]
      · rw [k, i] at found
        obtain ⟨name, value⟩ := item
        simp only at k found
        subst k
        obtain rfl := (Option.some.inj found).symm
        simp [lit]
      · rw [k, t] at found
        obtain ⟨name, value⟩ := item
        simp only at k found
        subst k
        obtain rfl := (Option.some.inj found).symm
        simp [lit]
    · intro present
      simp only [lit, List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl
      · exact member_some_mem ms _ _ (by rw [FvapiProof.Store.Formats.member_equal]; exact c)
      · exact member_some_mem ms _ _ (by rw [FvapiProof.Store.Formats.member_equal]; exact i)
      · exact member_some_mem ms _ _ (by rw [FvapiProof.Store.Formats.member_equal]; exact t))
  unfold chunkObject
  apply congrArg Fvapi.Json.Value.obj
  apply List.Perm.eq_of_pairwise (le := fun a b : String × Fvapi.Json.Value => a.1 < b.1) ?_
    (List.pairwise_map.mp sorted) litSorted permutation
  intro first second _ _ forward backward
  exact False.elim ((String.ne_of_lt (String.lt_trans forward backward)) rfl)

/-- The production chunk payload (`chunkValue`'s `Value.object`) is the literal object. -/
theorem object_chunk (caller index : String) (items : List Fvapi.Json.Value) :
    Fvapi.Json.Value.object [("caller_id", .str caller), ("index", .str index),
      ("items", .arr items)] = chunkObject caller index items := by
  obtain ⟨ms', objectIs, perm, sorted, -⟩ := FvapiProof.Json.object_law
    [("caller_id", .str caller), ("index", .str index), ("items", .arr items)]
  rw [objectIs]
  unfold chunkObject
  apply congrArg Fvapi.Json.Value.obj
  apply List.Perm.eq_of_pairwise (le := fun a b : String × Fvapi.Json.Value => a.1 ≤ b.1) ?_
    sorted ?_ perm
  · intro first second inFirst inSecond forward backward
    have sameKey : first.1 = second.1 := String.le_antisymm forward backward
    have inLit := perm.subset inFirst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inLit inSecond
    rcases inLit with rfl | rfl | rfl <;> rcases inSecond with rfl | rfl | rfl <;>
      first | rfl | (simp at sameKey)
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ .nil))
    · intro b member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · show "caller_id" ≤ "index"
        decide
      · show "caller_id" ≤ "items"
        decide
    · intro b member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      show "index" ≤ "items"
      decide
    · intro b member
      cases member

/-- A cache-world index chunk under the structural caller check: the literal chunk object of the
founder (its index name + items as stored), its cache bytes = that record's canonical encoding,
which decodes back to it. -/
theorem chunk_bytes {cache : ReadCache} {founder : String} {ref : AnyRecordRef}
    {payload : Fvapi.Json.Value} (kindIs : ref.kind = .indexChunk)
    (found : (cacheWorld cache).records ref = some payload)
    (callers : cache.all (structuralCallerMatches (cacheWorld cache) founder) = true) :
    payload = chunkObject founder (textAt payload "index") (arrayAt payload "items") ∧
    cacheSource cache (objectKey (.record ref)) = .bytes (encodeRecord .indexChunk payload) ∧
    decodeRecord .indexChunk (encodeRecord .indexChunk payload) = .ok payload := by
  have admissible := FvapiProof.Store.Formats.cache_world_payload_valid cache ref payload found
  rw [kindIs] at admissible
  simp only [cacheWorld] at found
  cases hc : cached cache (objectKey (.record ref)) with
  | none => simp [hc] at found
  | some item =>
    cases hd : decodeRecord ref.kind item.bytes with
    | error e => simp [hc, hd] at found
    | ok p' =>
      simp [hc, hd] at found
      subst found
      rw [kindIs] at hd
      have inCache : item ∈ cache := List.mem_of_find?_eq_some hc
      have keyIs : item.key = objectKey (.record ref) := by
        have := List.find?_some hc
        simpa using this
      obtain ⟨env, decodedEnv, kindEnv⟩ := FvapiProof.Store.LiveWalk.decodeRecord_kind hd
      obtain ⟨env', decodedEnv', payloadIs⟩ := FvapiProof.Store.AdmissionLoans.decodeRecord_ok hd
      rw [decodedEnv] at decodedEnv'
      obtain rfl := Except.ok.inj decodedEnv'
      -- the structural caller check on this cache entry
      have again : (cacheWorld cache).records ⟨.indexChunk, ref.digest, item.bytes.size⟩ =
          some p' := by
        have keySame : objectKey (.record (⟨.indexChunk, ref.digest, item.bytes.size⟩ :
            AnyRecordRef)) = objectKey (.record ref) := rfl
        simp [cacheWorld, keySame, hc, hd]
      have callerOk := List.all_eq_true.mp callers item inCache
      unfold structuralCallerMatches at callerOk
      rw [keyIs] at callerOk
      simp only [objectKey] at callerOk
      rw [decodedEnv] at callerOk
      simp only [kindEnv, again] at callerOk
      have caller : textAt p' "caller_id" = founder := by
        simpa [structuralKind] using callerOk
      -- the payload's three members
      obtain ⟨ms, isObj, keys, ⟨cs, callerAt⟩, ⟨is, indexAt⟩, ⟨xs, itemsAt⟩⟩ :=
        chunk_shape admissible
      have envValid := FvapiProof.Json.decode_valid _ _ decodedEnv
      have memberAt : member env "payload" = some p' := by
        cases m : member env "payload" with
        | none =>
          rw [payloadIs, field, m] at isObj
          cases isObj
        | some q =>
          rw [payloadIs, field, m]
          rfl
      have ordered := FvapiProof.Store.Startup.member_keys_ascend env p' "payload" envValid.2.2.2
        (by rw [FvapiProof.Store.Formats.member_equal]; exact memberAt)
      rw [isObj] at ordered callerAt indexAt itemsAt
      simp only [FvapiSpec.Json.keysAscend, Bool.and_eq_true, decide_eq_true_eq] at ordered
      have callerIs : cs = founder := by
        rw [isObj] at caller
        simpa [textAt, callerAt] using caller
      subst callerIs
      have shapeIs := obj_chunk ordered.1 keys callerAt indexAt itemsAt
      have textIs : textAt p' "index" = is := by
        rw [isObj]
        simp [textAt, indexAt]
      have arrayIs : arrayAt p' "items" = xs := by
        rw [isObj]
        simp [arrayAt, itemsAt]
      have reencoded : encodeRecord .indexChunk p' = item.bytes :=
        FvapiProof.Bytes.toList_inj.mp
          (FvapiProof.Store.Startup.reencode_record .indexChunk p'
            (FvapiSpec.StoreModel.toBytes item.bytes)
            ((FvapiProof.Store.Formats.decode_record_exact .indexChunk
              (FvapiSpec.StoreModel.toBytes item.bytes) (.ok p')).mp
              (by rw [FvapiSpec.StoreModel.bytesRoundTrip, hd]; rfl)))
      refine ⟨?_, ?_, ?_⟩
      · rw [textIs, arrayIs, isObj]
        exact shapeIs
      · unfold cacheSource
        rw [hc, reencoded]
      · rw [reencoded]
        exact hd

end Bytes

section Bound

open FvapiSpec.StoreModel in
/-- The logical names an index candidate's refs read: an entry, a row revision or an origin of
the state. -/
theorem item_refs_named (s : State) (kind : IndexKind) {item : IndexItem}
    (member : item ∈ indexCandidates s kind) {l : LogicalRef} (inRefs : l ∈ itemRefs item) :
    (∃ e ∈ s.entries.toList, l = .entry e.identity) ∨
    (∃ r ∈ s.revisions.toList, l = .row r.caller r.id r.revision) ∨
    (∃ o ∈ s.origins.toList, l = .origin o.caller o.id) := by
  cases kind
  case entries =>
    simp only [indexCandidates, FvapiProof.Store.Hist.map_eq, List.mem_map] at member
    obtain ⟨e, eIn, rfl⟩ := member
    simp only [itemRefs, List.mem_singleton] at inRefs
    exact Or.inl ⟨e, eIn, inRefs⟩
  case entryHeads =>
    simp only [indexCandidates, FvapiProof.Store.Hist.filter_eq, List.mem_map,
      List.mem_filter] at member
    obtain ⟨e, ⟨eIn, -⟩, rfl⟩ := member
    simp only [itemRefs, List.mem_singleton] at inRefs
    exact Or.inl ⟨e, eIn, inRefs⟩
  case spec =>
    simp only [indexCandidates, FvapiProof.Store.Hist.flatMap_eq, List.mem_flatMap,
      List.mem_map] at member
    obtain ⟨e, -, target, -, rfl⟩ := member
    simp [itemRefs] at inRefs
  case digest =>
    simp only [indexCandidates, FvapiProof.Store.Hist.flatMap_eq, List.mem_flatMap,
      List.mem_map] at member
    obtain ⟨e, -, target, -, rfl⟩ := member
    simp [itemRefs] at inRefs
  case subject =>
    simp only [indexCandidates, FvapiProof.Store.Hist.filterMap_eq, List.mem_filterMap,
      Option.map_eq_some_iff] at member
    obtain ⟨e, -, hash, -, rfl⟩ := member
    simp [itemRefs] at inRefs
  case rows =>
    simp only [indexCandidates, currentRows, FvapiProof.Store.Hist.filter_eq, List.mem_map,
      List.mem_filter] at member
    obtain ⟨r, ⟨rIn, -⟩, rfl⟩ := member
    simp only [itemRefs, List.mem_singleton] at inRefs
    exact Or.inr (Or.inl ⟨r, rIn, inRefs⟩)
  case openMiss =>
    simp only [indexCandidates, currentRows, FvapiProof.Store.Hist.filter_eq,
      List.mem_filterMap, List.mem_filter] at member
    obtain ⟨r, ⟨rIn, -⟩, chosen⟩ := member
    split at chosen
    · obtain rfl := Option.some.inj chosen
      simp only [itemRefs, List.mem_singleton] at inRefs
      exact Or.inr (Or.inl ⟨r, rIn, inRefs⟩)
    · cases chosen
  case idempotency =>
    simp only [indexCandidates, FvapiProof.Store.Hist.filterMap_eq, List.mem_filterMap] at member
    obtain ⟨o, oIn, chosen⟩ := member
    split at chosen
    · obtain ⟨key, -, rfl⟩ := Option.map_eq_some_iff.mp chosen
      simp only [itemRefs, List.mem_singleton] at inRefs
      exact Or.inr (Or.inr ⟨o, oIn, inRefs⟩)
    · cases chosen

open FvapiSpec.StoreModel in
/-- A valid state's entries, row revisions and origins name authority roots (production view). -/
theorem named_root {state : State} (valid : (toState state).Valid) {l : LogicalRef}
    (named : (∃ e ∈ state.entries.toList, l = .entry e.identity) ∨
      (∃ r ∈ state.revisions.toList, l = .row r.caller r.id r.revision) ∨
      (∃ o ∈ state.origins.toList, l = .origin o.caller o.id)) :
    l ∈ state.authority.flatMap Event.roots := by
  have back : ∀ x : LogicalRef,
      toLogicalRef x ∈ (toState state).authority.flatMap FvapiSpec.Store.Event.roots →
      x ∈ state.authority.flatMap Event.roots := by
    intro x member
    simp only [toState, chron_eq, List.flatMap_map, toEvent] at member
    rw [FvapiProof.Store.Hist.flatMap_eq]
    obtain ⟨e, eIn, inRoots⟩ := List.mem_flatMap.mp member
    obtain ⟨y, yIn, same⟩ := List.mem_map.mp inRoots
    have back := congrArg fromLogicalRef same
    simp only [logicalRefRoundTrip] at back
    subst back
    exact List.mem_flatMap.mpr ⟨e, eIn, yIn⟩
  rcases named with ⟨e, eIn, rfl⟩ | ⟨r, rIn, rfl⟩ | ⟨o, oIn, rfl⟩
  · apply back
    have root := FvapiProof.Store.StartupCongruence.entry_root valid (entry := toEntry e) (by
      simp only [toState, chron_eq]
      exact List.mem_map_of_mem eIn)
    simpa only [toLogicalRef, toEntry] using root
  · apply back
    have root := FvapiProof.Store.StartupCongruence.row_root valid (row := toRow r) (by
      simp only [toState, chron_eq]
      exact List.mem_map_of_mem rIn)
    simpa only [toLogicalRef, toRow] using root
  · apply back
    have root := FvapiProof.Store.StartupCongruence.origin_root valid (origin := toOrigin o) (by
      simp only [toState, chron_eq]
      exact List.mem_map_of_mem oIn)
    simpa only [toLogicalRef, toOrigin] using root

open private Fvapi.Store.CandidateData.logical Fvapi.Store.logicalAddress
  from Fvapi.Store.Candidates in
/-- An address that is not the unbound default (a generation-kind ref) names a binding. -/
theorem bound_of_kind {data : CandidateData} {l : LogicalRef}
    (kindNe : (data.address l).kind ≠ .generation) : BoundIn data l := by
  simp only [CandidateData.address] at kindNe
  cases found : (Fvapi.Store.CandidateData.logical data).get? (Fvapi.Store.logicalAddress l) with
  | none =>
    rw [found] at kindNe
    exact absurd rfl kindNe
  | some pair =>
    obtain ⟨stored, reference⟩ := pair
    by_cases same : stored = l
    · subst same
      exact ⟨reference, found⟩
    · rw [found] at kindNe
      simp only [same, ↓reduceIte] at kindNe
      exact absurd rfl kindNe

/-- A passed meaning check on an entry, origin or row name reads a ref of its record kind. -/
theorem meaning_kind {state : State} {address : AddressMap} {world : World} {l : LogicalRef}
    (ok : logicalMeaning state address world l = true)
    (family : (∃ e, l = .entry e) ∨ (∃ c i, l = .origin c i) ∨ (∃ c i r, l = .row c i r)) :
    (address l).kind ≠ .generation := by
  unfold logicalMeaning at ok
  dsimp only at ok
  split at ok
  · cases ok
  · unfold meaning at ok
    split at ok
    · cases ok
    · rcases family with ⟨e, rfl⟩ | ⟨c, i, rfl⟩ | ⟨c, i, r, rfl⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        intro bad
        exact absurd (bad.symm.trans ok.1) (by decide)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        intro bad
        exact absurd (bad.symm.trans ok.1) (by decide)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        intro bad
        exact absurd (bad.symm.trans ok.1) (by decide)

/-- Index items of a state growing into a valid one, whose authority roots all pass the meaning
check over `data`'s bindings, have their logical refs bound in `data`. -/
theorem index_bound {before state : State} {data : CandidateData} {world : World}
    (grows : Grows before state) (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (meanings : (state.authority.flatMap Event.roots).all
      (logicalMeaning state data.address world) = true)
    (kind : IndexKind) {item : IndexItem} (member : item ∈ index before kind)
    {l : LogicalRef} (inRefs : l ∈ itemRefs item) : BoundIn data l := by
  rw [mem_index] at member
  have named := item_refs_named before kind member inRefs
  have named' : (∃ e ∈ state.entries.toList, l = .entry e.identity) ∨
      (∃ r ∈ state.revisions.toList, l = .row r.caller r.id r.revision) ∨
      (∃ o ∈ state.origins.toList, l = .origin o.caller o.id) := by
    rcases named with ⟨e, eIn, eq⟩ | ⟨r, rIn, eq⟩ | ⟨o, oIn, eq⟩
    · exact Or.inl ⟨e, grows.entries.subset eIn, eq⟩
    · exact Or.inr (Or.inl ⟨r, grows.revisions.subset rIn, eq⟩)
    · exact Or.inr (Or.inr ⟨o, grows.origins.subset oIn, eq⟩)
  have root := named_root valid named'
  have ok := List.all_eq_true.mp meanings l root
  apply bound_of_kind
  apply meaning_kind ok
  rcases named' with ⟨e, -, rfl⟩ | ⟨r, -, rfl⟩ | ⟨o, -, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inl ⟨_, _, rfl⟩)

end Bound

section Typed

theorem p_references_obj {fields : List (String × Fvapi.Json.Value)}
    (plain : objectRefOf (.obj fields) = none) :
    references (.obj fields) = referencesMembers fields := by
  unfold references
  simp only [plain]

theorem p_references_arr (xs : List Fvapi.Json.Value) :
    references (.arr xs) = referencesList xs := by
  unfold references
  rfl

theorem p_references_ref {v : Fvapi.Json.Value} {x : ObjectRef} (shape : objectRefOf v = some x) :
    references v = [x] := by
  unfold references
  simp only [shape]

theorem p_members_sub {fields : List (String × Fvapi.Json.Value)} {name : String}
    {c : Fvapi.Json.Value} (inside : (name, c) ∈ fields) :
    ∀ x ∈ references c, x ∈ referencesMembers fields := by
  induction fields with
  | nil => cases inside
  | cons head rest ih =>
    intro x found
    obtain ⟨key, value⟩ := head
    simp only [referencesMembers, List.mem_append]
    rcases List.mem_cons.mp inside with same | later
    · cases same
      exact Or.inl found
    · exact Or.inr (ih later x found)

theorem p_list_sub {xs : List Fvapi.Json.Value} {c : Fvapi.Json.Value} (inside : c ∈ xs) :
    ∀ x ∈ references c, x ∈ referencesList xs := by
  induction xs with
  | nil => cases inside
  | cons head rest ih =>
    intro x found
    simp only [referencesList, List.mem_append]
    rcases List.mem_cons.mp inside with same | later
    · subst same
      exact Or.inl found
    · exact Or.inr (ih later x found)

theorem p_record_plain {fields : List Field} {v : Fvapi.Json.Value}
    (shape : Denotes (.record fields) v) (noHash : "sha256" ∉ fields.map Prod.fst) :
    objectRefOf v = none := by
  cases v with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj ms =>
    obtain ⟨_, keys, _⟩ := shape
    have absent : member (.obj ms) "sha256" = none := by
      simp only [member, Option.map_eq_none_iff, List.find?_eq_none]
      intro kv inside same
      have named : kv.1 = "sha256" := by simpa using same
      exact noHash (named ▸ keys kv inside)
    simp only [objectRefOf, absent]

theorem p_field_denotes {fields : List Field} {v : Fvapi.Json.Value} {name : String}
    {needed : Bool} {schema : Schema} (shape : Denotes (.record fields) v)
    (included : (name, needed, schema) ∈ fields) {c : Fvapi.Json.Value}
    (found : member v name = some c) : Denotes schema c := by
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
        simpa only [found] using listed.1
      · exact ih later listed.2

/-- A parsed leaf block's ref is the record ref at its edge's `object`. -/
theorem leafBlock_ref {stream : Stream} {v : Fvapi.Json.Value} {block : Block}
    (parsed : leafBlock? stream v = some block) :
    objectRefOf (field v "object") = some (.record block.ref) := by
  unfold leafBlock? at parsed
  obtain ⟨x, found, chosen⟩ := Option.bind_eq_some_iff.mp parsed
  cases x with
  | blob b => cases chosen
  | record ref =>
    cases stream <;>
    · dsimp only at chosen
      split at chosen
      · simp only [Option.some.injEq] at chosen
        subst chosen
        exact found
      · cases chosen

open FvapiProof.Store.Startup in
/-- A history node's child edge parsed as a leaf block: the block's ref is one of the node's record
edges (`references`, the visit's edge set for a non-generation record). -/
theorem leaf_edge {payload v : Fvapi.Json.Value} {stream : Stream} {block : Block}
    (admissible : PayloadAdmissible .historyNode payload) (inside : v ∈ arrayAt payload "children")
    (parsed : leafBlock? stream v = some block) :
    ObjectRef.record block.ref ∈ references payload := by
  have shape : Denotes historyPayload payload := admissible.1
  have plain : objectRefOf payload = none := p_record_plain shape (by decide)
  unfold arrayAt at inside
  cases childrenAt : member payload "children" with
  | none => simp [childrenAt] at inside
  | some c =>
    rw [childrenAt] at inside
    cases c with
    | arr cs =>
      have childDen : Denotes (.array 1 1024 edgeSchema) (.arr cs) :=
        p_field_denotes (name := "children") (needed := true)
          (schema := .array 1 1024 edgeSchema) shape
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_singleton_self _))))))))
          childrenAt
      have vDen : Denotes edgeSchema v := childDen.2.2 v inside
      have vPlain : objectRefOf v = none := p_record_plain vDen (by decide)
      have refAt := leafBlock_ref parsed
      cases payload with
      | null | bool _ | int _ | str _ | arr _ => simp [member] at childrenAt
      | obj ms =>
        rw [p_references_obj plain]
        refine p_members_sub (name := "children") (c := .arr cs)
          (member_some_mem ms "children" (.arr cs)
            (by rw [FvapiProof.Store.Formats.member_equal]; exact childrenAt)) _ ?_
        rw [p_references_arr]
        refine p_list_sub inside _ ?_
        cases v with
        | null | bool _ | int _ | str _ | arr _ =>
          simp [field, member, objectRefOf] at refAt
        | obj vs =>
          rw [p_references_obj vPlain]
          cases objectAt : member (.obj vs) "object" with
          | none =>
            rw [field, objectAt] at refAt
            simp [objectRefOf, member] at refAt
          | some o =>
            rw [field, objectAt] at refAt
            refine p_members_sub (name := "object") (c := o)
              (member_some_mem vs "object" o
                (by rw [FvapiProof.Store.Formats.member_equal]; exact objectAt)) _ ?_
            rw [p_references_ref (by simpa using refAt)]
            exact List.mem_singleton_self _
    | _ => simp at inside

/-- Every block of an accepted directory is a record edge of a stored, admissible history node. -/
theorem directoryAt_edges (fuel : Nat) (world : World) (stream : Stream)
    (reference : RecordRef .historyNode) (directory : Directory)
    (accepted : directoryAt? fuel world stream reference = some directory) :
    ∀ block ∈ directory.flatten, ∃ (node : AnyRecordRef) (payload : Fvapi.Json.Value),
      node.kind = .historyNode ∧ world.records node = some payload ∧
      PayloadAdmissible .historyNode payload ∧ ObjectRef.record block.ref ∈ references payload := by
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
              obtain ⟨-, -, -, identity⟩ := result
              subst directory
              intro block member
              simp only [Directory.flatten] at member
              obtain ⟨v, inside, decoded⟩ := FvapiProof.Store.Formats.mapM_member_exact _ _
                blocks parsed block member
              exact ⟨reference.erase, payload, rfl, found, schema,
                leaf_edge schema inside decoded⟩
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

/-- A successful typed read: the bytes hash to the ref's digest. -/
theorem readObject_digest {hash : Hash} {a : ObjectRef} {b : Bytes} {v : ObjectValue}
    (h : readObject hash a (.bytes b) = .ok v) : hash b = a.digest := by
  unfold readObject at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hd
        exact Classical.byContradiction fun ne => hd ne

end Typed

section Assembly

open FvapiProof.Store.LiveClosure in
/-- A successful visit reads every record edge of a cached record OK at the observations it
visited: valid, its bytes' length and hash. -/
theorem edge_read {hash : Hash} {observe : ObjectObservations} {root : ObjectRef}
    {cache : ReadCache} {reads : List ObjectKey}
    (visited : visitList hash observe [] [root] = (.ok cache, reads))
    (sameObserve : observe = cacheSource cache) {node : AnyRecordRef} {payload : Fvapi.Json.Value}
    (kindNode : node.kind = .historyNode) (found : (cacheWorld cache).records node = some payload)
    {edge : ObjectRef} (inside : edge ∈ references payload) :
    ∃ child, readObject hash edge (observe (objectKey edge)) = .ok child := by
  simp only [cacheWorld] at found
  cases hc : cached cache (objectKey (.record node)) with
  | none => simp [hc] at found
  | some item =>
    cases hd : decodeRecord node.kind item.bytes with
    | error e => simp [hc, hd] at found
    | ok p' =>
      simp [hc, hd] at found
      subst found
      have inCache : item ∈ cache := List.mem_of_find?_eq_some hc
      have keyIs : item.key = objectKey (.record node) := by
        have := List.find?_some hc
        simpa using this
      have keyIn : objectKey (.record node) ∈ reads := by
        rw [visit_reads_keys visited, ← keyIs]
        exact List.mem_map_of_mem inCache
      obtain ⟨reference, bytes, value, keyOf, observed, read⟩ :=
        visit_reads_validated visited _ keyIn
      have bytesIs : bytes = item.bytes := by
        rw [sameObserve] at observed
        unfold cacheSource at observed
        rw [hc] at observed
        cases observed
        rfl
      subst bytesIs
      cases reference with
      | blob b => simp [objectKey] at keyOf
      | record r' =>
        obtain ⟨p'', valueIs, decoded⟩ := FvapiProof.Store.AdmissionLoans.readObject_record_ok read
        obtain ⟨env, envAt, kindAt⟩ := FvapiProof.Store.LiveWalk.decodeRecord_kind decoded
        obtain ⟨env', envAt', kindAt'⟩ := FvapiProof.Store.LiveWalk.decodeRecord_kind hd
        rw [envAt] at envAt'
        obtain rfl := Except.ok.inj envAt'
        rw [kindAt] at kindAt'
        have sameKind : r'.kind = node.kind := Option.some.inj kindAt'
        rw [sameKind, hd] at decoded
        obtain rfl := Except.ok.inj decoded
        obtain ⟨_, _, edgeFacts, _⟩ := visit_closure visited
        have edges : valueEdges value = references p' := by
          rw [valueIs, sameKind, kindNode]
          simp [valueEdges, payloadEdges]
        obtain ⟨-, -, child, childRead⟩ := edgeFacts _ keyIn (.record r') item.bytes value keyOf
          (by rw [sameObserve]; unfold cacheSource; rw [hc]) read edge (edges ▸ inside)
        exact ⟨child, childRead⟩

open private Fvapi.Store.Startup.reconstruct from Fvapi.Store.Startup in
/-- `reconstruct`'s passed meaning + structural-caller guards over its returned state + data. -/
theorem reconstruct_guards {hash : Hash} {limits : Limits} {current generation : Fvapi.Json.Value}
    {root : AnyRecordRef} {cache : ReadCache} {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache
      selected = .ok sealed) :
    (sealed.state.authority.flatMap Event.roots).all
        (logicalMeaning sealed.state sealed.data.address (cacheWorld cache)) = true ∧
      cache.all (structuralCallerMatches (cacheWorld cache) sealed.state.founder) = true := by
  open FvapiProof.Store.StartupSound in
  unfold Fvapi.Store.Startup.reconstruct at accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨values, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨initial, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨⟨working, data⟩, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨meanings, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨callers, accepted⟩ := guard_ok accepted
  obtain ⟨authority, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨requests, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨answers, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨changes, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨views, -, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  exact ⟨Classical.not_not.mp meanings, Classical.not_not.mp callers⟩

open FvapiProof.Store.LiveClosure FvapiProof.Store.LiveStartup in
/-- SW-K2 clean refs at startup (both routes: the resumable route computes `startup`): every
recorded chunk ref of the opened root's sidecars is `Held` in its data under the startup's hash.
Each covered slice's ref = a leaf ref of the selected checkpoint directory, read OK by the
startup's own closure visit (exact typed ref); its bytes = the canonical chunk record of the
founder (structural caller check) + kind with the slice through the opened bindings (the view's
items check); every slice item's refs bound (the meaning check). Tail edits keep a ref only on a
covered part. Premise: the opened state valid (as `startup_chunks`). -/
theorem startup_clean {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads))
    (valid : (FvapiSpec.StoreModel.toState sealed.state).Valid) :
    CleanRefs sealed.state.founder hash sealed.chunks sealed.data := by
  unfold startup at opened
  rcases decoded : decodeCurrent current with error | value
  · rw [decoded] at opened
    simp at opened
  rw [decoded] at opened
  dsimp only at opened
  rcases after : Startup.afterCurrent hash limits value objects with ⟨result, vreads, checked⟩
  rw [after] at opened
  simp only [Prod.mk.injEq] at opened
  obtain ⟨rfl, rfl⟩ := opened
  unfold Startup.afterCurrent at after
  rcases chosen : objectRefOf (field value "generation") with _ | ref
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases ref with blobRef | root
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases visit : visitList hash objects [] [.record root] with ⟨loaded, visitReads⟩
  simp only [chosen, visit] at after
  rcases loaded with error | cache
  · simp at after
  rcases record : (cacheWorld cache).records root with _ | generation
  · simp [record, Fvapi.Store.Startup.graph] at after
  simp only [record] at after
  by_cases numbers : numberAt value "number" = numberAt generation "number"
  case neg => simp [numbers] at after
  simp only [numbers, ne_eq, not_true_eq_false, ↓reduceIte, Prod.mk.injEq] at after
  obtain ⟨recon, rfl, -⟩ := after
  obtain ⟨values, initial, -, retainedAt, replayed⟩ :=
    (FvapiProof.Store.StartupSound.reconstruct_ok recon).replay
  have physical := replayGroups_physical _ _ _ _ _ _ _ replayed
  have observeEq : sealed.data.observe = cacheSource cache := by
    funext key
    rw [physical.1, visit_retained visit retainedAt key, cacheObserve_source]
  have visited : visitList hash sealed.data.observe [] [.record root] =
      (.ok cache, visitReads) := by
    rw [observeEq]
    exact (visit_replay visit).1
  obtain ⟨chunksIs, viewsAt⟩ := reconstruct_chunks recon
  obtain ⟨meanings, callers⟩ := reconstruct_guards recon
  intro kind k p found
  rw [chunksIs, sidecars_get] at found
  unfold IndexChunks.ofStartup at found
  rcases kept_extend kind _ _ _ _ k p found with none | ⟨k', old⟩
  · intro r refIs
    rw [none] at refIs
    cases refIs
  obtain ⟨itemsEq, blockFacts⟩ := view_blocks (viewsAt kind)
  obtain ⟨b, bIn, refIs, gIs, sub⟩ := ofCovered_parts
    (f := indexItemValue sealed.data.address) (g := blockItems (cacheWorld cache)) itemsEq.symm
    (fun b member => block_count (blockFacts b member).2.1) old
  intro r refIs'
  rw [refIs] at refIs'
  obtain rfl := Option.some.inj refIs'
  obtain ⟨kindIs, storedB, dirRef, d, dirAt, inDir⟩ := blockFacts b bIn
  obtain ⟨payload, foundB, -, -, indexAt⟩ :=
    (FvapiProof.Store.Formats.block_stored_iff _ _ b).mp storedB
  have indexIs : textAt payload "index" = indexName kind := indexAt
  obtain ⟨payloadIs, bytesAt, decodes⟩ := chunk_bytes kindIs foundB callers
  have itemsAt : arrayAt payload "items" = p.items.map (indexItemValue sealed.data.address) := by
    rw [← gIs]
    simp [blockItems, foundB]
  rw [indexIs, itemsAt] at payloadIs
  have valueIs : payload = chunkValue sealed.state.founder kind sealed.data.address p.items := by
    rw [payloadIs]
    unfold chunkValue
    rw [object_chunk]
  rw [valueIs] at bytesAt decodes
  have held : sealed.data.observe (objectKey (.record b.ref)) = .bytes (encodeRecord .indexChunk
      (chunkValue sealed.state.founder kind sealed.data.address p.items)) := by
    rw [observeEq]
    exact bytesAt
  obtain ⟨node, payloadN, nodeKind, nodeFound, -, edgeIn⟩ :=
    directoryAt_edges 6 (cacheWorld cache) (.checkpoint kind) dirRef d dirAt b inDir
  obtain ⟨child, readOk⟩ := edge_read visited observeEq nodeKind nodeFound edgeIn
  rw [held] at readOk
  have validRef : (ObjectRef.record b.ref).Valid :=
    FvapiProof.Store.LiveWalk.readObject_valid readOk
  have lengthIs := FvapiProof.Store.AdmissionLoans.readObject_ok_len readOk
  have digestIs := readObject_digest readOk
  refine ⟨?_, validRef, ⟨_, decodes⟩, ?_, held⟩
  · have digestIs' : hash (encodeRecord .indexChunk
        (chunkValue sealed.state.founder kind sealed.data.address p.items)) = b.ref.digest :=
      digestIs
    have lengthIs' : (encodeRecord .indexChunk
        (chunkValue sealed.state.founder kind sealed.data.address p.items)).size =
        b.ref.bytes := lengthIs
    unfold FvapiProof.Store.N4Spine.recordRef
    rw [digestIs', lengthIs', ← kindIs]
    all_goals rfl
  · intro item member l inRefs
    exact index_bound (grows_restrict sealed.state valid _) valid meanings kind (sub item member)
      inRefs

end Assembly

#print axioms startup_clean

end FvapiProof.Store.K2CleanStartup
