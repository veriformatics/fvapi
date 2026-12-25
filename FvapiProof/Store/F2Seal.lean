import FvapiProof.Store.F2Authority
import FvapiProof.Store.AppendList
import FvapiProof.Store.AppendExact

open private Fvapi.Store.appendItems Fvapi.Store.appendItemsSpine Fvapi.Store.partitions
  Fvapi.Store.finishLive Fvapi.Store.generationValue Fvapi.Store.refreshViewsChunks
  from Fvapi.Store.Seal
open private Fvapi.Store.CandidateData.objects Fvapi.Store.objectAddress
  from Fvapi.Store.Candidates
open private FvapiProof.Store.History.expectedBlockKind from FvapiProof.Store.AppendTop

/-! Store walks SW-K2 F2, producers: the shipped seal keeps `AuthorityStored` (the new head reads
back through the production reader: OLD subtrees + leaf blocks from the previous root's read,
appended nodes from the writer's `HeadStored`, appended segments from their own puts, every block's
generation stamp from P18 segment admissibility), and genesis establishes it. -/
namespace FvapiProof.Store.F2Seal

open Fvapi.Store FvapiProof.Store.LiveSeal FvapiProof.Store.N4Spine FvapiProof.Store.K2Clean
  FvapiProof.Store.K2Seal FvapiProof.Store.F2History FvapiProof.Store.F2Authority

section Records

/-- Kept bytes keep every record the world decoded from them. -/
theorem keeps_records {a b : CandidateData} (keeps : Keeps a b) {r : AnyRecordRef}
    {p : Fvapi.Json.Value} (found : a.world.records r = some p) : b.world.records r = some p := by
  change Option.bind _ (fun bytes => (decodeRecord r.kind bytes).toOption) = some p at found
  obtain ⟨bytes, got, decoded⟩ := Option.bind_eq_some_iff.mp found
  have observed : a.observe (objectKey (.record r)) = .bytes bytes := by
    unfold CandidateData.observe
    rw [got]
    rfl
  have kept := keeps _ _ observed
  unfold CandidateData.observe at kept
  cases got' : (Fvapi.Store.CandidateData.objects b).get?
      (Fvapi.Store.objectAddress (objectKey (.record r))) with
  | none =>
    rw [got'] at kept
    cases kept
  | some bytes' =>
    rw [got'] at kept
    simp only [Option.map_some, Option.getD_some, SourceRead.bytes.injEq] at kept
    subst kept
    change Option.bind _ (fun bytes => (decodeRecord r.kind bytes).toOption) = some p
    rw [got']
    exact decoded

theorem blockStored_mono {W W' : World} (mono : ∀ r p, W.records r = some p → W'.records r = some p)
    {st : Stream} {b : Block} (stored : blockStored W st b = true) :
    blockStored W' st b = true ∧ blockItems W' b = blockItems W b := by
  obtain ⟨p, found, rest⟩ := (FvapiProof.Store.Formats.block_stored_iff W st b).mp stored
  have found' := mono _ _ found
  refine ⟨(FvapiProof.Store.Formats.block_stored_iff W' st b).mpr ⟨p, found', rest⟩, ?_⟩
  simp only [blockItems, found, found']

theorem flatMap_items {W W' : World} (mono : ∀ r p, W.records r = some p → W'.records r = some p)
    {st : Stream} {bs : List Block} (stored : ∀ b ∈ bs, blockStored W st b = true) :
    bs.flatMap (blockItems W') = bs.flatMap (blockItems W) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.flatMap_cons]
    rw [(blockStored_mono mono (stored b (List.mem_cons_self ..))).2,
      ih (fun c member => stored c (List.mem_cons_of_mem _ member))]

end Records

section Reader

theorem readsDirectory_mono {W W' : World}
    (mono : ∀ r p, W.records r = some p → W'.records r = some p) {d : Directory}
    (reads : ReadsDirectory W d) : ReadsDirectory W' d := by
  induction reads with
  | leaf found matched checked =>
    exact .leaf (mono _ _ found) matched (List.all_eq_true.mpr fun b member =>
      (blockStored_mono mono (List.all_eq_true.mp checked b member)).1)
  | branch found matched _ ih => exact .branch (mono _ _ found) matched ih

theorem readsDirectory_blocks {W : World} {d : Directory} (valid : d.Valid)
    (reads : ReadsDirectory W d) : ∀ b ∈ d.flatten, blockStored W d.stream b = true := by
  induction reads with
  | leaf _ _ checked =>
    intro b member
    exact List.all_eq_true.mp checked b (by simpa only [Directory.flatten] using member)
  | branch _ _ _ ih =>
    cases valid with
    | branch _ _ _ _ _ childValid streams =>
      intro b member
      simp only [Directory.flatten, List.mem_flatMap] at member
      obtain ⟨child, childIn, bIn⟩ := member
      have stored := ih child childIn (childValid child childIn) b bIn
      rw [(streams child childIn).1] at stored
      exact stored

/-- A production directory read that succeeds is a `ReadsDirectory` reading (one way: the
converse needs validity, admissible records and enough fuel, `F2History.directoryAt_of_reads`). -/
theorem readsDirectory_of_at (W : World) (st : Stream) (fuel : Nat) :
    ∀ (ref : RecordRef .historyNode) (d : Directory),
      directoryAt? fuel W st ref = some d → ReadsDirectory W d := by
  induction fuel with
  | zero =>
    intro ref d accepted
    simp [directoryAt?] at accepted
  | succ fuel ih =>
    intro ref d accepted
    cases found : W.records ref.erase with
    | none => simp [directoryAt?, found] at accepted
    | some payload =>
      by_cases schema : PayloadAdmissible .historyNode payload
      · by_cases same : field payload "stream" = streamValue st
        · by_cases zero : numberAt payload "level" = 0
          · cases parsed : (arrayAt payload "children").mapM (leafBlock? st) with
            | none =>
              simp only [directoryAt?, found, bind, Option.bind, schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, ite_true, parsed,
                reduceCtorEq] at accepted
            | some blocks =>
              simp only [directoryAt?, found, bind, Option.bind, schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, ite_true, parsed] at accepted
              have result : blocks.all (blockStored W st) = true ∧
                  directoryValid (.leaf ref st (rangeOf payload) blocks) = true ∧
                  nodeMatches (.leaf ref st (rangeOf payload) blocks) payload = true ∧
                  Directory.leaf ref st (rangeOf payload) blocks = d := by
                simpa only [Option.ite_none_right_eq_some, Bool.and_eq_true,
                  Option.some.injEq, and_assoc] using accepted
              obtain ⟨checked, -, matched, identity⟩ := result
              subst identity
              exact .leaf found matched checked
          · cases parsed : (arrayAt payload "children").mapM (fun edge =>
                (historyRef? (field edge "object")).bind fun child =>
                  directoryAt? fuel W st child) with
            | none =>
              simp only [Option.bind] at parsed
              simp only [directoryAt?, found, bind, Option.bind, schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, parsed, reduceCtorEq] at accepted
            | some children =>
              simp only [Option.bind] at parsed
              simp only [directoryAt?, found, bind, Option.bind, schema, same, zero,
                not_true_eq_false, ne_self_iff_false, ite_false, parsed] at accepted
              have result : directoryValid (.branch ref st (rangeOf payload)
                    (numberAt payload "level") (numberAt payload "blocks") children) = true ∧
                  nodeMatches (.branch ref st (rangeOf payload) (numberAt payload "level")
                    (numberAt payload "blocks") children) payload = true ∧
                  Directory.branch ref st (rangeOf payload) (numberAt payload "level")
                    (numberAt payload "blocks") children = d := by
                simpa only [Option.ite_none_right_eq_some, Bool.and_eq_true,
                  Option.some.injEq, and_assoc] using accepted
              obtain ⟨-, matched, identity⟩ := result
              subst identity
              refine .branch found matched fun child member => ?_
              obtain ⟨edge, _, decoded⟩ :=
                FvapiProof.Store.Formats.mapM_member_exact _ _ children parsed child member
              obtain ⟨childRef, _, childAccepted⟩ := Option.bind_eq_some_iff.mp decoded
              exact ih childRef child childAccepted
        · simp [directoryAt?, found, schema, same] at accepted
      · simp [directoryAt?, found, schema] at accepted

/-- What a successful history read returns: the empty head, or the stored root directory the
reader selected (valid, of the requested stream, every block's generation checked). -/
theorem historyHead_facts {s : State} {w : World} {hv : Fvapi.Json.Value} {st : Stream}
    {h : Head} (read : historyHead? s w hv st = some h) :
    h = ⟨st, 0, 0, none⟩ ∨
      ∃ d, h = ⟨st, d.range.count, d.blocks, some d⟩ ∧ directoryAt? 6 w st d.ref = some d ∧
        d.RootValid ∧ d.stream = st ∧ d.flatten.all (blockGeneration s w st) = true := by
  by_cases headLocal : HeadLocal hv
  · by_cases zero : numberAt hv "count" = 0
    · left
      have identity : (⟨st, 0, 0, none⟩ : Head) = h := by
        simpa [historyHead?, headLocal, zero] using read
      exact identity.symm
    · cases referenceAt : historyRef? (field hv "root") with
      | none => simp [historyHead?, headLocal, zero, referenceAt] at read
      | some reference =>
        cases directoryAt : directoryAt? 6 w st reference with
        | none => simp [historyHead?, headLocal, zero, referenceAt, directoryAt] at read
        | some directory =>
          have properties :=
            FvapiProof.Store.Formats.directory_at_sound 6 w st reference directory directoryAt
          have checks : rootDirectoryValid directory = true ∧
              (field hv "root" = refValue directory.ref.erase ∧
               numberAt hv "level" = directory.level ∧
               numberAt hv "count" = directory.range.count ∧
               numberAt hv "blocks" = directory.blocks) ∧
              directory.flatten.all (blockGeneration s w st) = true ∧
              (⟨st, directory.range.count, directory.blocks, some directory⟩ : Head) = h := by
            simpa only [historyHead?, headLocal, zero, not_true_eq_false, ite_false,
              referenceAt, directoryAt, bind, Option.bind, Option.ite_none_right_eq_some,
              Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, and_assoc] using read
          obtain ⟨root, -, generations, identity⟩ := checks
          right
          refine ⟨directory, identity.symm, ?_,
            (FvapiProof.Store.Formats.root_directory_valid_iff _).mp root, properties.2.1,
            generations⟩
          rw [properties.1]
          exact directoryAt
  · simp [historyHead?, headLocal] at read

/-- The items a head selects, block by block. -/
def headItems (w : World) (h : Head) : List Fvapi.Json.Value :=
  h.root.toList.flatMap fun d => d.flatten.flatMap (blockItems w)

theorem headItems_blocks (w : World) (h : Head) :
    headItems w h = (h.root.toList.flatMap Directory.flatten).flatMap (blockItems w) := by
  unfold headItems
  cases h.root with
  | none => rfl
  | some d => simp

theorem historyItems_of_head {s : State} {w : World} {hv : Fvapi.Json.Value} {st : Stream}
    {h : Head} (read : historyHead? s w hv st = some h) :
    historyItems? s w hv st = some (headItems w h) := by
  unfold historyItems?
  rw [read]
  rfl

end Reader

section Generations

theorem eventValue_generation (A : AddressMap) (e : Event) :
    numberAt (eventValue A e) "generation" = e.generation := by
  simp [eventValue, jsonObject, numberAt, FvapiProof.Store.StartupProject.member_object]

/-- P18: every item of an authority segment carries the segment's generation. -/
theorem segment_generation {p : Fvapi.Json.Value} (admissible : PayloadAdmissible .segment p)
    (streamIs : field p "stream" = streamValue .authority) :
    ∀ item ∈ arrayAt p "items", numberAt item "generation" = numberAt p "generation" := by
  have name : textAt (field p "stream") "name" = "authority" := by
    rw [streamIs]
    simp [streamValue, jsonObject, textAt, FvapiProof.Store.StartupProject.member_object]
  obtain ⟨-, checks⟩ := admissible
  simp only [PayloadLocal, name, ite_true] at checks
  exact fun item member => (checks.2.2.1 item member).2

/-- P18 stamps every block of an authority history: blocks at consecutive positions whose items
read the events at those positions (under an encoder keeping the generation field). -/
theorem blocks_generation {s : State} {W : World} {enc : Event → Fvapi.Json.Value}
    (genOf : ∀ e, numberAt (enc e) "generation" = e.generation) :
    ∀ (B : List Block) (count : Nat) (evs : List Event),
      FvapiProof.Store.History.Consecutive count (B.map Block.range) →
      (∀ b ∈ B, b.stream = .authority ∧ b.ref.kind = .segment ∧
        blockStored W .authority b = true) →
      B.flatMap (blockItems W) = evs.map enc →
      (∀ i e, evs[i]? = some e → s.authority.toList[count + i]? = some e) →
      ∀ b ∈ B, blockGeneration s W .authority b = true
  | [], _, _, _, _, _, _ => fun _ member => nomatch member
  | b :: rest, count, evs, chain, facts, items, positions => by
    obtain ⟨firstIs, chainRest⟩ := chain
    obtain ⟨streamIs, kindIs, stored⟩ := facts b (List.mem_cons_self ..)
    obtain ⟨p, found, admissible, lengthIs, streamField, -, -⟩ :=
      (FvapiProof.Store.Formats.block_stored_iff W .authority b).mp stored
    rw [kindIs] at admissible
    have itemsB : blockItems W b = arrayAt p "items" := by simp [blockItems, found]
    rw [List.flatMap_cons, itemsB] at items
    have takeIs : (evs.take b.range.count).map enc = arrayAt p "items" := by
      rw [List.map_take, ← items, List.take_left' lengthIs]
    have dropIs : (evs.drop b.range.count).map enc = rest.flatMap (blockItems W) := by
      rw [List.map_drop, ← items, List.drop_left' lengthIs]
    have lenEvs : b.range.count ≤ evs.length := by
      have total := congrArg List.length items
      simp only [List.length_append, List.length_map] at total
      omega
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · simp only [blockGeneration, streamIs, ne_eq, not_true_eq_false, ↓reduceIte, found,
        kindIs, streamField, decide_true, Bool.true_and,
        List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro o lt
      obtain ⟨e, eAt⟩ : ∃ e, evs[o]? = some e :=
        ⟨evs[o], List.getElem?_eq_getElem (by omega)⟩
      have stateAt := positions o e eAt
      have itemAt : (arrayAt p "items")[o]? = some (enc e) := by
        rw [← takeIs, List.getElem?_map, List.getElem?_take_of_lt lt, eAt]
        rfl
      have stamp := segment_generation admissible streamField (enc e)
        (List.mem_of_getElem? itemAt)
      rw [genOf] at stamp
      have pos : c.range.first + o = (count + o) + 1 := by omega
      unfold expectedStreamGeneration
      rw [pos]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        FvapiProof.Store.Hist.getElem?_eq, stateAt, Option.map_some, stamp]
    · refine blocks_generation genOf rest (count + b.range.count) (evs.drop b.range.count)
        chainRest (fun c m => facts c (List.mem_cons_of_mem _ m)) dropIs.symm ?_ c later
      intro i e eAt
      rw [List.getElem?_drop] at eAt
      have stateAt := positions _ _ eAt
      rwa [← Nat.add_assoc] at stateAt

end Generations

section Append

theorem partitions_flatten {α : Type} : ∀ (fuel : Nat) (xs : List α), xs.length ≤ fuel →
    (Fvapi.Store.partitions fuel xs).flatten = xs
  | 0, xs, bound => by
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst empty
    simp [Fvapi.Store.partitions]
  | _ + 1, [], _ => by simp [Fvapi.Store.partitions]
  | fuel + 1, x :: xs, bound => by
    have shorter : ((x :: xs).drop 1024).length ≤ fuel := by
      simp only [List.length_drop, List.length_cons] at bound ⊢
      omega
    simp only [Fvapi.Store.partitions, List.flatten_cons]
    rw [partitions_flatten fuel _ shorter]
    exact List.take_append_drop 1024 (x :: xs)

theorem appendItems_nil {founder : String} {hash : Hash} {generation : Nat}
    {initial : CandidateData} {old : Head} :
    Fvapi.Store.appendItems founder hash generation initial old [] = .ok (initial, old) := by
  unfold Fvapi.Store.appendItems
  simp [Fvapi.Store.partitions]
  rfl

/-- A successful append from a valid head stands in the reviewed append relation. -/
theorem appendDirectory_rel (shape : FvapiSpec.Store.Formats.Sha256Output32) {caller : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) {head next : Head}
    {added : List Block} (valid : head.Valid)
    (ran : appendDirectory caller head added = .ok next) : AppendDirectory head next added := by
  by_cases related : ∃ final, AppendDirectory head final added
  · obtain ⟨final, relation⟩ := related
    obtain ⟨fit, blocksBound, countBound⟩ :=
      FvapiProof.Store.History.fitOfRelation _ _ _ relation
    obtain ⟨actual, run, actualRelation, -, -⟩ :=
      FvapiProof.Store.History.appendDirectoryFits shape caller callerValid head added valid
        fit blocksBound countBound
    rw [run] at ran
    cases ran
    exact actualRelation
  · rw [FvapiProof.Store.History.appendDirectoryRefuses shape caller callerValid added head valid
      (fun final relation => related ⟨final, relation⟩)] at ran
    cases ran

/-- The append loop over item chunks: one stored segment block per chunk, items in order. -/
theorem forIn_blocks
    {f : List Fvapi.Json.Value → CandidateData × Head →
      Except ReadError (ForInStep (CandidateData × Head))}
    (step : ∀ items data head r, head.Valid → head.stream = .authority →
      f items (data, head) = .ok r → ∃ data' next block, r = .yield (data', next) ∧
        AppendDirectory head next [block] ∧ (∃ d, next.root = some d) ∧ Keeps data data' ∧
        blockStored data'.world .authority block = true ∧
        blockItems data'.world block = items) :
    ∀ (chunks : List (List Fvapi.Json.Value)) (data : CandidateData) (head : Head)
      (out : CandidateData × Head), head.Valid → head.stream = .authority →
      forIn chunks (data, head) f = .ok out →
      ∃ added, AppendDirectory head out.2 added ∧ Keeps data out.1 ∧
        (∀ b ∈ added, blockStored out.1.world .authority b = true) ∧
        added.flatMap (blockItems out.1.world) = chunks.flatten
  | [], data, head, out, valid, _, ran => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨[], FvapiProof.Store.History.appendHeadRefl head valid, keeps_refl _,
      (fun _ member => nomatch member), rfl⟩
  | items :: rest, data, head, out, valid, streamIs, ran => by
    rw [List.forIn_cons] at ran
    obtain ⟨r, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨data', next, block, rfl, relation, ⟨d, rootIs⟩, keeps, stored, itemsIs⟩ :=
      step items data head r valid streamIs first
    have nextStream : next.stream = .authority := relation.2.2.1.symm.trans streamIs
    obtain ⟨added, relation', keeps', stored', items'⟩ :=
      forIn_blocks step rest data' next out relation.2.1 nextStream ran
    have mono : ∀ r p, data'.world.records r = some p → out.1.world.records r = some p :=
      fun _ _ found => keeps_records keeps' found
    obtain ⟨storedOut, itemsOut⟩ := blockStored_mono mono stored
    have headCount := (FvapiProof.Store.History.headFacts head valid).1
    have nextCount := (FvapiProof.Store.History.headFacts next relation.2.1).1
    have flat := relation.2.2.2.1
    refine ⟨block :: added, ?_, keeps_trans keeps keeps', ?_, ?_⟩
    · have chained := FvapiProof.Store.History.appendHeadTrans head next out.2 [block] added
        relation relation' ⟨d, rootIs⟩ (by
          rw [headCount, nextCount]
          unfold FvapiProof.Store.History.headBlocks
          rw [← flat]
          simp)
      simpa using chained
    · intro b member
      rcases List.mem_cons.mp member with rfl | later
      · exact storedOut
      · exact stored' b later
    · rw [List.flatMap_cons, itemsOut, itemsIs, items', List.flatten_cons]

/-- The frozen authority append: the blocks it adds are stored segments reading the values. -/
theorem appendItems_blocks (shape : FvapiSpec.Store.Formats.Sha256Output32) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {generation : Nat}
    {initial : CandidateData} {old : Head} {values : List Fvapi.Json.Value}
    {data : CandidateData} {head : Head} (valid : old.Valid) (streamIs : old.stream = .authority)
    (ran : Fvapi.Store.appendItems founder sha256 generation initial old values =
      .ok (data, head)) :
    ∃ added, AppendDirectory old head added ∧ Keeps initial data ∧
      (∀ b ∈ added, blockStored data.world .authority b = true) ∧
      added.flatMap (blockItems data.world) = values := by
  unfold Fvapi.Store.appendItems at ran
  dsimp only at ran
  obtain ⟨final, loop, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, rfl⟩ := ran
  have result := forIn_blocks ?step _ initial old final valid streamIs loop
  · rwa [partitions_flatten _ _ (Nat.le_refl _)] at result
  · intro items d h r validH streamH stepped
    obtain ⟨⟨withSegment, segment⟩, put, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    split at stepped
    · obtain ⟨next, bad, -⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
      simp [throw, throwThe, MonadExceptOf.throw] at bad
    · rename_i next appended
      obtain ⟨next', pureAt, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
      simp only [pure, Except.pure, Except.ok.injEq] at pureAt
      subst pureAt
      split at stepped
      · obtain ⟨failed, bad, -⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
        simp [throw, throwThe, MonadExceptOf.throw] at bad
      · rename_i directory rootIs
        obtain ⟨prepared, prepare, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
        simp only [pure, Except.pure, Except.ok.injEq] at stepped
        subst stepped
        obtain ⟨kindIs, segmentAt⟩ := putRecord_reads put
        have found := keeps_records (prepareDirectory_keeps prepare) segmentAt
        have admissible := world_admissible prepared segment _ found
        rw [kindIs] at admissible
        refine ⟨prepared, next, _, rfl, appendDirectory_rel shape callerValid validH appended,
          ⟨directory, rootIs⟩, keeps_trans (putRecord_keeps put) (prepareDirectory_keeps prepare),
          ?_, ?_⟩
        · refine (FvapiProof.Store.Formats.block_stored_iff _ .authority _).mpr
            ⟨_, found, by rw [kindIs]; exact admissible, ?_⟩
          simp [streamH, field, numberAt, arrayAt, FvapiProof.Store.StartupProject.member_object]
          omega
        · simp [blockItems, found, arrayAt, FvapiProof.Store.StartupProject.member_object]

end Append

section Producers

/-- The authority head an append produces reads back exactly: OLD subtrees + blocks from the
previous read (in a grown world), appended nodes from the writer's evidence, appended segments
from their puts, every block's stamp from P18. -/
theorem append_reads (shape : FvapiSpec.Store.Formats.Sha256Output32) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {s s' : State}
    {W : World} {D D' R : CandidateData} {L L' : Head} {generation : Nat}
    {enc : Event → Fvapi.Json.Value}
    (genOf : ∀ e, numberAt (enc e) "generation" = e.generation)
    (old : historyHead? s W (headValue L) .authority = some L)
    (oldItems : headItems W L = s.authority.toList.map enc)
    (grown : ∀ r p, W.records r = some p → R.world.records r = some p)
    (pre : s.authority.toList <+: s'.authority.toList)
    (ran : Fvapi.Store.appendItems founder sha256 generation D L
      ((s'.authority.toList.drop s.authority.toList.length).map enc) = .ok (D', L'))
    (keeps : Keeps D' R)
    (nodes : s'.authority.toList.drop s.authority.toList.length ≠ [] →
      HeadStored founder R L') :
    historyHead? s' R.world (headValue L') .authority = some L' ∧
      headItems R.world L' = s'.authority.toList.map enc := by
  obtain ⟨t, whole⟩ := pre
  have freshIs : s'.authority.toList.drop s.authority.toList.length = t := by
    rw [← whole, List.drop_left]
  rw [freshIs] at ran nodes
  have oldFacts := historyHead_facts old
  have validL : L.Valid := by
    rcases oldFacts with hL | ⟨d, hL, -, rootValid, streamIs, -⟩ <;> rw [hL]
    · exact ⟨trivial, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨trivial, Or.inr ⟨d, rfl, rootValid, streamIs, rfl, rfl⟩⟩
  have streamL : L.stream = .authority := by
    rcases oldFacts with hL | ⟨d, hL, -⟩ <;> rw [hL]
  have oldStored : ∀ b ∈ L.root.toList.flatMap Directory.flatten,
      blockStored W .authority b = true := by
    rcases oldFacts with hL | ⟨d, hL, dirAt, rootValid, streamIs, -⟩ <;> rw [hL]
    · intro b member
      simp at member
    · intro b member
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        at member
      have stored := readsDirectory_blocks rootValid.1
        (readsDirectory_of_at W .authority 6 d.ref d dirAt) b member
      rwa [streamIs] at stored
  obtain ⟨added, relation, -, storedAdded, itemsAdded⟩ :=
    appendItems_blocks shape callerValid validL streamL ran
  have validL' := relation.2.1
  have streamL' : L'.stream = .authority := relation.2.2.1.symm.trans streamL
  have flat := relation.2.2.2.1
  have monoD : ∀ r p, D'.world.records r = some p → R.world.records r = some p :=
    fun _ _ found => keeps_records keeps found
  have allStored : ∀ b ∈ L'.root.toList.flatMap Directory.flatten,
      blockStored R.world .authority b = true := by
    rw [← flat]
    intro b member
    rcases List.mem_append.mp member with oldIn | newIn
    · exact (blockStored_mono grown (oldStored b oldIn)).1
    · exact (blockStored_mono monoD (storedAdded b newIn)).1
  have items : headItems R.world L' = s'.authority.toList.map enc := by
    rw [headItems_blocks, ← flat, List.flatMap_append, flatMap_items grown oldStored,
      flatMap_items monoD storedAdded, ← headItems_blocks, oldItems, itemsAdded, ← whole,
      List.map_append]
  have rootFacts : ∀ d', L'.root = some d' → d'.RootValid ∧ d'.stream = .authority := by
    intro d' rootIs
    rcases validL'.2 with ⟨none, -, -⟩ | ⟨d'', rootIs', rootValid, streamD, -, -⟩
    · rw [rootIs] at none
      cases none
    · rw [rootIs] at rootIs'
      cases rootIs'
      exact ⟨rootValid, streamD.trans streamL'⟩
  refine ⟨?_, items⟩
  rw [← streamL']
  cases rootIs : L'.root with
  | none => exact historyHead_empty validL' rootIs
  | some d' =>
    obtain ⟨rootValid, streamD⟩ := rootFacts d' rootIs
    have blocksIs : L'.root.toList.flatMap Directory.flatten = d'.flatten := by simp [rootIs]
    have reads : ReadsDirectory R.world d' := by
      by_cases empty : t = []
      · subst empty
        rw [List.map_nil, appendItems_nil] at ran
        simp only [Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨-, same⟩ := ran
        rw [← same] at rootIs
        rcases oldFacts with hL | ⟨d, hL, dirAt, -, -, -⟩ <;> rw [hL] at rootIs
        · cases rootIs
        · have e : d = d' := Option.some.inj rootIs
          subst e
          exact readsDirectory_mono grown (readsDirectory_of_at W .authority 6 d.ref d dirAt)
      · refine reads_of_nodeStored ((nodes empty).2 d' rootIs) rootValid.1 ?_
        intro b member
        rw [streamD]
        exact allStored b (by rw [blocksIs]; exact member)
    refine historyHead_of_reads (world_admissible R) validL' rootIs reads ?_
    rw [streamL']
    refine List.all_eq_true.mpr (blocks_generation genOf d'.flatten 0 s'.authority.toList
      (FvapiProof.Store.History.flattenConsecutive d' rootValid.1 0 (by rw [rootValid.2.1]))
      ?_ ?_ ?_)
    · intro b member
      obtain ⟨bStream, -, -, kind⟩ :=
        FvapiProof.Store.History.flattenBlockFacts d' rootValid.1 b member
      refine ⟨bStream.trans streamD, kind.trans (by rw [streamD] <;> rfl),
        allStored b (by rw [blocksIs]; exact member)⟩
    · rw [← items, headItems_blocks, blocksIs]
    · intro i e eAt
      simpa using eAt

theorem finishLive_put {founder : String} {hash : Hash} {state : State} {data : CandidateData}
    {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)} {now : Nat}
    {root : SealedRoot}
    (ran : Fvapi.Store.finishLive founder hash state data layout before now = .ok root) :
    data.putRecord hash .generation
        (Fvapi.Store.generationValue founder state layout (before.map Prod.fst) now) =
      .ok (root.data, root.reference) := by
  unfold Fvapi.Store.finishLive at ran
  dsimp only at ran
  by_cases same : founder = state.founder
  case neg =>
    simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at ran
  obtain ⟨⟨written, reference⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨_, _, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  rw [same]
  exact put

theorem generation_authority (founder : String) (state : State) (layout : RootLayout)
    (previous : Option AnyRecordRef) (now : Nat) :
    field (Fvapi.Store.generationValue founder state layout previous now) "authority" =
      headValue layout.authority := by
  unfold Fvapi.Store.generationValue
  cases previous <;>
    simp [field, optionalValue, FvapiProof.Store.StartupProject.member_object]

/-- The shipped seal's authority append, its later writes and its generation record. -/
theorem sealBatchChunks_authority (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {founder : String} (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder))
    {limits : Limits} {before root : SealedRoot} {state : State} {candidate : CandidateData}
    {now : Nat} (spine : SpineInv before) (keeps : Keeps before.data candidate)
    (sealed : sealBatchChunks founder limits before state candidate now = .ok root) :
    ∃ d1 dPre : CandidateData,
      Fvapi.Store.appendItems founder sha256 state.generation candidate before.layout.authority
        ((state.authority.drop before.state.authority.length).map
          (eventValue candidate.address)) = .ok (d1, root.layout.authority) ∧
      (state.authority.drop before.state.authority.length ≠ [] →
        HeadStored founder d1 root.layout.authority) ∧
      Keeps d1 dPre ∧
      dPre.putRecord sha256 .generation
        (Fvapi.Store.generationValue founder state root.layout (some before.reference) now) =
          .ok (root.data, root.reference) ∧
      root.state = state := by
  obtain ⟨⟨validA, validR, validAn, validC⟩, storedA, storedR, storedAn, storedC⟩ := spine
  unfold sealBatchChunks at sealed
  dsimp only at sealed
  obtain ⟨⟨d1, h1, w1⟩, r1, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c1 := certified_stored (founder := founder) storedA keeps
  have s1 := (appendItemsSpine_spec shape callerValid validA c1).2 _ r1
  have k1 := keeps_trans keeps (appendItemsSpine_keeps shape callerValid validA c1 r1)
  have frozen := r1
  rw [(appendItemsSpine_spec shape callerValid validA c1).1] at frozen
  obtain ⟨⟨fd, fh⟩, frozenRun, same⟩ := FvapiProof.Store.TierB.map_eq_ok frozen
  simp only [Prod.mk.injEq] at same
  obtain ⟨dataSame, headSame, flagIs⟩ := same
  dsimp only at sealed
  obtain ⟨⟨d2, h2, w2⟩, r2, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c2 := certified_stored (founder := founder) storedR k1
  have k12 := appendItemsSpine_keeps shape callerValid validR c2 r2
  dsimp only at sealed
  obtain ⟨⟨d3, h3, w3⟩, r3, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c3 := certified_stored (founder := founder) storedAn (keeps_trans k1 k12)
  have k23 := appendItemsSpine_keeps shape callerValid validAn c3 r3
  dsimp only at sealed
  obtain ⟨⟨d4, h4, w4⟩, r4, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c4 := certified_stored (founder := founder) storedC (keeps_trans (keeps_trans k1 k12) k23)
  have k34 := appendItemsSpine_keeps shape callerValid validC c4 r4
  dsimp only at sealed
  obtain ⟨⟨d5, views, side⟩, r5, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨sealedRoot, r6, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  obtain ⟨stateEq, layoutEq, -, -, -⟩ := finishLive_spec r6
  have put := finishLive_put r6
  have authorityIs : sealedRoot.layout.authority = fh := by
    rw [layoutEq, headSame]
  refine ⟨fd, d5, ?_, ?_, ?_, ?_, stateEq⟩
  · show _ = Except.ok (fd, sealedRoot.layout.authority)
    rw [authorityIs]
    exact frozenRun
  · intro nonempty
    have flagged : w1 = true := by
      rw [← flagIs]
      have notEmpty : ((state.authority.drop before.state.authority.length).map
          (eventValue candidate.address)).isEmpty = false := by
        cases dropped : state.authority.drop before.state.authority.length with
        | nil => exact absurd dropped nonempty
        | cons x xs => rfl
      rw [notEmpty]
      rfl
    show HeadStored founder fd sealedRoot.layout.authority
    rw [authorityIs, dataSame, headSame]
    exact s1.2 flagged
  · rw [dataSame]
    exact keeps_trans k12 (keeps_trans k23 (keeps_trans k34 (refreshViewsChunks_keeps r5)))
  · show d5.putRecord sha256 .generation
      (Fvapi.Store.generationValue founder state sealedRoot.layout (some before.reference) now) =
        .ok (sealedRoot.data, sealedRoot.reference)
    rw [layoutEq]
    exact put

/-- F2 seal step: a seal from a root whose stored authority reads back, over a candidate whose
bytes + bindings grow from the root's and whose authority extends the root's, keeps the stored
authority reading back (the generation names the new head; the head + its items read exactly). -/
theorem seal_authority (shape : FvapiSpec.Store.Formats.Sha256Output32) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (spine : SpineInv before) (stored : AuthorityStored before)
    (keeps : Keeps before.data candidate) (logical : LogicalKeeps before.data candidate)
    (bound : ∀ l ∈ before.state.authority.flatMap Event.roots, BoundIn before.data l)
    (extended : before.state.authority.toList <+: state.authority.toList)
    (sealed : sealBatchChunks founder limits before state candidate now = .ok root) :
    AuthorityStored root := by
  obtain ⟨d1, dPre, frozen, nodes, keepsPre, put, stateIs⟩ :=
    sealBatchChunks_authority shape callerValid spine keeps sealed
  obtain ⟨kindIs, genAt⟩ := putRecord_reads put
  have keepsRoot : Keeps d1 root.data := keeps_trans keepsPre (putRecord_keeps put)
  have keepsAll : Keeps before.data root.data :=
    keeps_trans keeps (keeps_trans (appendItems_keeps frozen) keepsRoot)
  have address := sealBatchChunks_address sealed
  have oldItems : headItems before.data.world before.layout.authority =
      before.state.authority.toList.map (eventValue candidate.address) := by
    have items := stored.items
    unfold AuthorityItems at items
    rw [historyItems_of_head stored.head] at items
    rw [Option.some.inj items]
    apply List.map_congr_left
    intro e member
    refine (eventValue_keeps logical fun l lIn => bound l ?_).symm
    rw [FvapiProof.Store.Hist.flatMap_eq]
    exact List.mem_flatMap.mpr ⟨e, member, lIn⟩
  have dropIs : state.authority.drop before.state.authority.length =
      state.authority.toList.drop before.state.authority.toList.length := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq]
  rw [dropIs] at frozen nodes
  obtain ⟨headRead, itemsRead⟩ := append_reads shape callerValid
    (eventValue_generation candidate.address) stored.head oldItems
    (fun _ _ found => keeps_records keepsAll found) extended frozen keepsRoot
    (fun nonempty => headStored_keeps (nodes nonempty) keepsRoot)
  refine ⟨⟨kindIs, _, genAt, generation_authority _ _ _ _ _⟩, ?_, ?_⟩
  · rw [stateIs]
    exact headRead
  · unfold AuthorityItems
    rw [stateIs, address, historyItems_of_head headRead, itemsRead]

/-- F2 genesis: the genesis root's stored authority = the empty head, read back exactly. -/
theorem genesis_authority {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder sha256 store now = .ok root) : AuthorityStored root := by
  unfold sealGenesisLive at sealed
  have put := finishLive_put sealed
  obtain ⟨stateIs, layoutIs, -, -, -⟩ := finishLive_spec sealed
  obtain ⟨kindIs, genAt⟩ := putRecord_reads put
  have empty : root.layout.authority = ⟨.authority, 0, 0, none⟩ := by rw [layoutIs]
  have headRead : historyHead? root.state root.data.world (headValue root.layout.authority)
      .authority = some root.layout.authority := by
    rw [empty]
    exact historyHead_empty (h := ⟨.authority, 0, 0, none⟩) ⟨trivial, Or.inl ⟨rfl, rfl, rfl⟩⟩
      rfl
  refine ⟨⟨kindIs, _, genAt, ?_⟩, headRead, ?_⟩
  · rw [generation_authority, layoutIs]
  · unfold AuthorityItems
    rw [historyItems_of_head headRead, stateIs, empty]
    simp [headItems]

end Producers

#print axioms keeps_records
#print axioms readsDirectory_of_at
#print axioms historyHead_facts
#print axioms blocks_generation
#print axioms appendItems_blocks
#print axioms append_reads
#print axioms seal_authority
#print axioms genesis_authority

end FvapiProof.Store.F2Seal
