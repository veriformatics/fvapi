import FvapiProof.Store.F2Seal
import FvapiProof.Store.StartupCurrent

open private Fvapi.Store.Startup.reconstruct Fvapi.Store.Startup.history
  Fvapi.Store.Startup.required Fvapi.Store.Startup.graph from Fvapi.Store.Startup

/-! Store walks SW-K2 F2, startup producer: both startup routes open a root whose stored authority
reads back. Reconstruct's own authority `history` check selects the head + its items; the
generation's head value is that head's encoding (strict head schema + canonical member order). -/
namespace FvapiProof.Store.F2Startup

open Fvapi.Store FvapiProof.Store.F2History FvapiProof.Store.F2Authority FvapiProof.Store.F2Seal

section HeadValue

/-- What a successful history read checked of the head value. -/
theorem historyHead_value {s : State} {w : World} {hv : Fvapi.Json.Value} {st : Stream}
    {h : Head} (read : historyHead? s w hv st = some h) :
    numberAt hv "count" = h.count ∧ numberAt hv "blocks" = h.blocks ∧
      (h.root = none → ¬ present hv "root" ∧ ¬ present hv "level") ∧
      (∀ d, h.root = some d → present hv "root" ∧ present hv "level" ∧
        field hv "root" = refValue d.ref.erase ∧ numberAt hv "level" = d.level) := by
  by_cases headLocal : HeadLocal hv
  · by_cases zero : numberAt hv "count" = 0
    · have identity : (⟨st, 0, 0, none⟩ : Head) = h := by
        simpa [historyHead?, headLocal, zero] using read
      subst identity
      rcases headLocal with ⟨-, blocks0, noRoot, noLevel⟩ | ⟨positive, -⟩
      · exact ⟨zero, blocks0, fun _ => ⟨noRoot, noLevel⟩, fun d absent => by cases absent⟩
      · omega
    · cases referenceAt : historyRef? (field hv "root") with
      | none => simp [historyHead?, headLocal, zero, referenceAt] at read
      | some reference =>
        cases directoryAt : directoryAt? 6 w st reference with
        | none => simp [historyHead?, headLocal, zero, referenceAt, directoryAt] at read
        | some directory =>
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
          obtain ⟨-, ⟨rootIs, levelIs, countIs, blocksIs⟩, -, identity⟩ := checks
          subst identity
          have presence : present hv "root" ∧ present hv "level" := by
            rcases headLocal with ⟨zero', -⟩ | ⟨-, -, rootP, levelP, -⟩
            · exact absurd zero' zero
            · exact ⟨rootP, levelP⟩
          refine ⟨countIs, blocksIs, (fun absent => by cases absent), fun d rootAt => ?_⟩
          have e : directory = d := Option.some.inj rootAt
          subst e
          exact ⟨presence.1, presence.2, rootIs, levelIs⟩
  · simp [historyHead?, headLocal] at read

/-- Two member lists with strictly ascending keys and the same lookups are equal. -/
theorem members_ext {left right : List (String × Fvapi.Json.Value)}
    (leftOrder : (left.map Prod.fst).Pairwise (· < ·))
    (rightOrder : (right.map Prod.fst).Pairwise (· < ·))
    (same : ∀ name, FvapiSpec.Store.member (.obj left) name =
      FvapiSpec.Store.member (.obj right) name) : left = right := by
  have leftUnique : (left.map Prod.fst).Nodup := leftOrder.imp String.ne_of_lt
  have rightUnique : (right.map Prod.fst).Nodup := rightOrder.imp String.ne_of_lt
  have leftPairs : left.Nodup := (List.pairwise_map.mp leftOrder).imp fun lt equal =>
    (String.ne_of_lt lt) (congrArg Prod.fst equal)
  have rightPairs : right.Nodup := (List.pairwise_map.mp rightOrder).imp fun lt equal =>
    (String.ne_of_lt lt) (congrArg Prod.fst equal)
  have permutation : left.Perm right := (List.perm_ext_iff_of_nodup leftPairs rightPairs).mpr (by
    intro item
    constructor
    · intro present
      have found := FvapiProof.Store.Formats.member_of_mem left leftUnique item present
      exact FvapiProof.Store.Startup.member_some_mem right item.1 item.2
        ((same item.1).symm.trans found)
    · intro present
      have found := FvapiProof.Store.Formats.member_of_mem right rightUnique item present
      exact FvapiProof.Store.Startup.member_some_mem left item.1 item.2
        ((same item.1).trans found))
  apply List.Perm.eq_of_pairwise (le := fun a b : String × Fvapi.Json.Value => a.1 < b.1) ?_
    (List.pairwise_map.mp leftOrder) (List.pairwise_map.mp rightOrder) permutation
  intro first second _ _ forward backward
  exact False.elim ((String.ne_of_lt (String.lt_trans forward backward)) rfl)

/-- A head value's members in key order. -/
def headLiteral (h : Head) : List (String × Fvapi.Json.Value) :=
  match h.root with
  | none => [("blocks", .int h.blocks), ("count", .int h.count)]
  | some d => [("blocks", .int h.blocks), ("count", .int h.count), ("level", .int d.level),
      ("root", refValue d.ref.erase)]

theorem headLiteral_sorted (h : Head) : ((headLiteral h).map Prod.fst).Pairwise (· < ·) := by
  unfold headLiteral
  cases h.root <;> (simp only [List.map_cons, List.map_nil]; decide)

theorem headValue_literal (h : Head) : headValue h = .obj (headLiteral h) := by
  unfold headLiteral
  cases rootIs : h.root with
  | none =>
    have input : headValue h =
        Fvapi.Json.Value.object [("count", .int h.count), ("blocks", .int h.blocks)] := by
      simp [headValue, rootIs]
    obtain ⟨ms', objectIs, perm, sorted, -⟩ :=
      FvapiProof.Json.object_law [("count", .int (h.count : Int)), ("blocks", .int h.blocks)]
    rw [input, objectIs]
    apply congrArg Fvapi.Json.Value.obj
    have swapped := perm.trans (List.Perm.swap _ _ _)
    apply List.Perm.eq_of_pairwise (le := fun a b : String × Fvapi.Json.Value => a.1 ≤ b.1) ?_
      sorted ?_ swapped
    · intro first second inFirst inSecond forward backward
      have sameKey : first.1 = second.1 := String.le_antisymm forward backward
      have inLit := swapped.subset inFirst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inLit inSecond
      rcases inLit with rfl | rfl <;> rcases inSecond with rfl | rfl <;>
        first | rfl | (simp at sameKey)
    · exact List.pairwise_map.mp (by simp only [List.map_cons, List.map_nil]; decide)
  | some d =>
    have input : headValue h = Fvapi.Json.Value.object [("count", .int h.count),
        ("blocks", .int h.blocks), ("root", refValue d.ref.erase), ("level", .int d.level)] := by
      simp [headValue, rootIs]
    obtain ⟨ms', objectIs, perm, sorted, -⟩ := FvapiProof.Json.object_law
      [("count", .int (h.count : Int)), ("blocks", .int h.blocks), ("root", refValue d.ref.erase),
        ("level", .int d.level)]
    rw [input, objectIs]
    apply congrArg Fvapi.Json.Value.obj
    have swapped := perm.trans ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))
    apply List.Perm.eq_of_pairwise (le := fun a b : String × Fvapi.Json.Value => a.1 ≤ b.1) ?_
      sorted ?_ swapped
    · intro first second inFirst inSecond forward backward
      have sameKey : first.1 = second.1 := String.le_antisymm forward backward
      have inLit := swapped.subset inFirst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inLit inSecond
      rcases inLit with rfl | rfl | rfl | rfl <;> rcases inSecond with rfl | rfl | rfl | rfl <;>
        first | rfl | (simp at sameKey)
    · exact List.pairwise_map.mp (by simp only [List.map_cons, List.map_nil]; decide)

/-- A canonical head value the reader accepted under the strict head schema is the encoding of
the head it returned. -/
theorem headValue_of_read {s : State} {w : World} {hv : Fvapi.Json.Value} {st : Stream}
    {h : Head} (shape : FvapiSpec.Store.Denotes FvapiSpec.Store.headSchema hv)
    (ordered : FvapiSpec.Json.keysAscend hv = true)
    (read : historyHead? s w hv st = some h) : headValue h = hv := by
  obtain ⟨countIs, blocksIs, emptyFacts, rootFacts⟩ := historyHead_value read
  rw [headValue_literal]
  cases hv with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj ms =>
    have keysIn : ∀ kv ∈ ms, kv.1 ∈ ["count", "blocks", "root", "level"] := shape.2.1
    obtain ⟨countF, blocksF, -, levelF, -⟩ := shape.2.2
    simp only [FvapiSpec.Json.keysAscend, Bool.and_eq_true, decide_eq_true_eq] at ordered
    have numberField : ∀ {name : String} {n : Nat} {c : Fvapi.Json.Value},
        member (.obj ms) name = some c →
        FvapiSpec.Store.Denotes (FvapiSpec.Store.atom .number) c →
        numberAt (.obj ms) name = n → member (.obj ms) name = some (.int (n : Int)) := by
      intro name n c found cShape numberIs
      cases c <;>
        simp only [FvapiSpec.Store.atom, FvapiSpec.Store.Denotes,
          FvapiSpec.Store.ScalarDenotes] at cShape
      rename_i i
      simp only [numberAt, found] at numberIs
      rw [found, ← numberIs, Int.toNat_of_nonneg cShape.1]
    have countMember : member (.obj ms) "count" = some (.int (h.count : Int)) := by
      split at countF
      · cases countF
      · rename_i c found
        rw [FvapiProof.Store.Formats.member_equal] at found
        exact numberField found countF countIs
    have blocksMember : member (.obj ms) "blocks" = some (.int (h.blocks : Int)) := by
      split at blocksF
      · cases blocksF
      · rename_i c found
        rw [FvapiProof.Store.Formats.member_equal] at found
        exact numberField found blocksF blocksIs
    have rootMember : member (.obj ms) "root" = h.root.map (fun d => refValue d.ref.erase) := by
      cases rootIs : h.root with
      | none =>
        have absent := (emptyFacts rootIs).1
        cases found : member (.obj ms) "root" with
        | none => rfl
        | some x => exact absurd (by simp [present, found]) absent
      | some d =>
        obtain ⟨-, -, fieldIs, -⟩ := rootFacts d rootIs
        cases found : member (.obj ms) "root" with
        | none =>
          simp only [field, found, Option.getD_none] at fieldIs
          cases fieldIs
        | some x =>
          simp only [field, found, Option.getD_some] at fieldIs
          rw [fieldIs]
          rfl
    have levelMember : member (.obj ms) "level" = h.root.map (fun d => .int (d.level : Int)) := by
      cases rootIs : h.root with
      | none =>
        have absent := (emptyFacts rootIs).2
        cases found : member (.obj ms) "level" with
        | none => rfl
        | some x => exact absurd (by simp [present, found]) absent
      | some d =>
        obtain ⟨-, levelP, -, levelIs⟩ := rootFacts d rootIs
        split at levelF
        · rename_i found
          rw [FvapiProof.Store.Formats.member_equal] at found
          simp [present, found] at levelP
        · rename_i c found
          rw [FvapiProof.Store.Formats.member_equal] at found
          exact numberField found levelF levelIs
    have otherMember : ∀ name, name ≠ "count" → name ≠ "blocks" → name ≠ "root" →
        name ≠ "level" → member (.obj ms) name = none := by
      intro name notCount notBlocks notRoot notLevel
      cases found : member (.obj ms) name with
      | none => rfl
      | some child =>
        have specFound : FvapiSpec.Store.member (.obj ms) name = some child := by
          rw [FvapiProof.Store.Formats.member_equal]
          exact found
        have known := keysIn (name, child)
          (FvapiProof.Store.Startup.member_some_mem ms name child specFound)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at known
        rcases known with same | same | same | same
        · exact absurd same notCount
        · exact absurd same notBlocks
        · exact absurd same notRoot
        · exact absurd same notLevel
    apply congrArg Fvapi.Json.Value.obj
    apply members_ext (headLiteral_sorted h) ordered.1
    intro name
    simp only [FvapiProof.Store.Formats.member_equal]
    unfold headLiteral
    by_cases isCount : name = "count"
    · subst isCount
      rw [countMember]
      cases h.root <;> simp [member, List.find?]
    by_cases isBlocks : name = "blocks"
    · subst isBlocks
      rw [blocksMember]
      cases h.root <;> simp [member, List.find?]
    by_cases isRoot : name = "root"
    · subst isRoot
      rw [rootMember]
      cases h.root <;> simp [member, List.find?]
    by_cases isLevel : name = "level"
    · subst isLevel
      rw [levelMember]
      cases h.root <;> simp [member, List.find?]
    rw [otherMember name isCount isBlocks isRoot isLevel]
    have countDifferent : ("count" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm isCount)
    have blocksDifferent : ("blocks" == name) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm isBlocks)
    have rootDifferent : ("root" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm isRoot)
    have levelDifferent : ("level" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm isLevel)
    cases h.root <;>
      simp [member, List.find?, countDifferent, blocksDifferent, rootDifferent, levelDifferent]

end HeadValue

section Startup

/-- Cache-world payloads were decoded from canonical JSON: their keys ascend (as
`SnapshotCollections.cache_world_ascend`, below this module's imports). -/
theorem cache_world_ascend (cache : ReadCache) (ref : AnyRecordRef) (payload : Fvapi.Json.Value)
    (found : (cacheWorld cache).records ref = some payload) :
    FvapiSpec.Json.keysAscend payload = true := by
  simp only [cacheWorld] at found
  cases selected : cached cache (objectKey (.record ref)) with
  | none => simp [selected] at found
  | some entry =>
    cases decoded : decodeRecord ref.kind entry.bytes with
    | error error => simp [selected, decoded] at found
    | ok actual =>
      simp [selected, decoded] at found
      cases found
      have outcome : FvapiSpec.Store.EnvelopeOutcome
          (FvapiSpec.Store.Formats.Convert.kind ref.kind)
          (FvapiSpec.StoreModel.toBytes entry.bytes) (.ok payload) :=
        (FvapiProof.Store.Formats.decode_record_exact ref.kind
          (FvapiSpec.StoreModel.toBytes entry.bytes) (.ok payload)).mp
          (by rw [FvapiSpec.StoreModel.bytesRoundTrip, decoded]; rfl)
      cases outcome with
      | @ok v generic _ _ =>
        have ordered := generic.2.1.2.2.2
        unfold FvapiSpec.Store.field
        cases located : FvapiSpec.Store.member v "payload" with
        | none => rfl
        | some c =>
          exact FvapiProof.Store.Startup.member_keys_ascend v c "payload" ordered located

/-- CURRENT's decoded `generation` field names a `generation` record. -/
theorem current_root_kind {bytes : Bytes} {value : Fvapi.Json.Value} {root : AnyRecordRef}
    (decoded : decodeCurrent bytes = .ok value)
    (chosen : objectRefOf (field value "generation") = some (.record root)) :
    root.kind = .generation := by
  have outcome : FvapiSpec.Store.CurrentOutcome (FvapiSpec.StoreModel.toBytes bytes) (.ok value) :=
    (FvapiProof.Store.Formats.decode_current_exact (FvapiSpec.StoreModel.toBytes bytes)
      (.ok value)).mp (by rw [FvapiSpec.StoreModel.bytesRoundTrip, decoded]; rfl)
  obtain ⟨specRoot, fieldIs, -⟩ := FvapiProof.Store.Startup.current_generation
    (.bytes (FvapiSpec.StoreModel.toBytes bytes))
    value (FvapiSpec.Store.CurrentRead.bytes outcome)
  have bridge := FvapiProof.Store.Formats.object_ref_of (field value "generation")
  rw [chosen, ← FvapiProof.Store.Formats.field_equal, fieldIs,
    FvapiProof.Store.SnapshotLocal.object_ref_value] at bridge
  have inner : FvapiSpec.Store.Formats.Convert.object (.record root) =
      .record specRoot.erase := Option.some.inj bridge
  injection inner with records
  have kinds : FvapiSpec.Store.Formats.Convert.kind root.kind = .generation :=
    congrArg FvapiSpec.Store.AnyRecordRef.kind records
  have back := congrArg FvapiSpec.Store.Formats.Convert.kindBack kinds
  rw [FvapiProof.Store.Formats.kind_back] at back
  exact back

theorem history_ok {state : State} {world : World} {head : Fvapi.Json.Value} {stream : Stream}
    {items : List Fvapi.Json.Value} {selected : Head}
    (ran : Fvapi.Store.Startup.history state world head stream items = .ok selected) :
    historyHead? state world head stream = some selected ∧ headItems world selected = items := by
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

/-- Reconstruct's authority check: the reader at the generation's head value returns the root's
cached head, whose items are the replayed authority under the replayed data's bindings. -/
theorem reconstruct_authority {hash : Hash} {limits : Limits}
    {current generation : Fvapi.Json.Value} {root : AnyRecordRef} {cache : ReadCache}
    {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache selected =
      .ok sealed) :
    historyHead? sealed.state (cacheWorld cache) (field generation "authority") .authority =
        some sealed.layout.authority ∧
      headItems (cacheWorld cache) sealed.layout.authority =
        sealed.state.authority.toList.map (eventValue sealed.data.address) := by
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
  obtain ⟨authority, authorityAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨requests, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨answers, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨changes, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨views, -, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  obtain ⟨headAt, itemsAt⟩ := history_ok authorityAt
  refine ⟨headAt, ?_⟩
  rw [itemsAt, FvapiProof.Store.Hist.map_eq]

/-- F2 startup (both routes): the opened root's stored authority reads back. -/
theorem startup_authority {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    AuthorityStored sealed := by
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
  obtain ⟨recon, -, -⟩ := after
  have kind := current_root_kind decoded chosen
  obtain ⟨-, refEq, -⟩ := FvapiProof.Store.LiveStartup.reconstruct_live recon
  obtain ⟨values, initial, -, retainedAt, replayed⟩ :=
    (FvapiProof.Store.StartupSound.reconstruct_ok recon).replay
  have physical := FvapiProof.Store.LiveStartup.replayGroups_physical _ _ _ _ _ _ _ replayed
  have worldIs : sealed.data.world = cacheWorld cache :=
    FvapiProof.Store.SnapshotRetain.observe_world sealed.data cache fun key => by
      rw [physical.1, FvapiProof.Store.LiveStartup.visit_retained visit retainedAt key]
  obtain ⟨read, itemsIs⟩ := reconstruct_authority recon
  have admissible :=
    FvapiProof.Store.Formats.cache_world_payload_valid cache root generation record
  rw [kind] at admissible
  have genOrdered :=
    cache_world_ascend cache root generation record
  obtain ⟨genShape, -⟩ :=
    (FvapiProof.Store.Formats.payload_admissible .generation generation).mp admissible
  cases generation with
  | null | bool _ | int _ | str _ | arr _ => cases genShape
  | obj gms =>
    obtain ⟨child, found, childShape⟩ := FvapiProof.Store.Startup.required_member genShape.2.2
      (show FvapiSpec.Store.required "authority" FvapiSpec.Store.headSchema ∈ _ by simp)
    have childOrdered := FvapiProof.Store.Startup.member_keys_ascend (.obj gms) child
      "authority" genOrdered found
    have fieldIs : field (.obj gms) "authority" = child := by
      simp only [field, ← FvapiProof.Store.Formats.member_equal, found, Option.getD_some]
    rw [fieldIs] at read
    have valueIs := headValue_of_read childShape childOrdered read
    refine ⟨⟨by rw [refEq]; exact kind, .obj gms, by rw [worldIs, refEq]; exact record,
      by rw [fieldIs, valueIs]⟩, ?_, ?_⟩
    · rw [valueIs, worldIs]
      exact read
    · unfold AuthorityItems
      rw [valueIs, worldIs, historyItems_of_head read, itemsIs]

end Startup

#print axioms headValue_of_read
#print axioms current_root_kind
#print axioms reconstruct_authority
#print axioms startup_authority

end FvapiProof.Store.F2Startup
