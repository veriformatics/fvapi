import FvapiProof.Store.RenewWrite
import FvapiProof.Store.RenewCount
import FvapiProof.Store.Texts
import FvapiProof.Store.G4Step

open private Fvapi.Store.insertObject from Fvapi.Store.Candidates
open private Fvapi.Store.writeSpine from FvapiRef.Store.Prepare
open private Fvapi.Store.appendItemsSpine from FvapiRef.Store.Seal
open private Fvapi.Store.appendItemsRenewed Fvapi.Store.finishRenewed from Fvapi.Store.Seal
open private Fvapi.Store.appendBlock from Fvapi.Store.History

/-! Cost close C2: the shipped seal (`sealBatchRenewed`) = `sealBatchPoints`, root or first error,
from every root whose heads + live set are exact over a candidate that keeps its bytes. -/
namespace FvapiProof.Store.RenewSeal

open Fvapi.Store Fvapi.Json FvapiProof.Store.LiveSeal FvapiProof.Store.LiveExact
  FvapiProof.Store.N4Spine FvapiProof.Store.NodeAdmissible FvapiProof.Store.RenewWalk
  FvapiProof.Store.RenewCount FvapiProof.Store.RenewWrite

variable {hash : Fvapi.Store.Hash} {founder : String}

/-! ### A written node is known -/

theorem references_edge (edge : NodeEdge) :
    references (NodeText.value edge) = [.record edge.object] := by
  rw [NodeText.value, NodeText.edge_sorted]
  simp [references, objectRefOf, member, referencesMembers]

theorem references_edges : ∀ edges : List NodeEdge,
    referencesList (edges.map NodeText.value) = edges.map fun edge => .record edge.object
  | [] => by simp [referencesList]
  | edge :: rest => by simp [referencesList, references_edge, references_edges rest]

theorem references_stream (stream : Stream) : references (streamValue stream) = [] := by
  cases stream <;>
    simp [streamValue, entryValue, jsonObject, Value.object, Value.sortMembers, List.mergeSort,
      references, objectRefOf, member, referencesMembers]

theorem node_edges (node : Directory) :
    payloadEdges .historyNode (payloadOf founder node) = childRefs node := by
  rw [payloadOf_edges, NodeText.payload_sorted]
  simp [payloadEdges, references, objectRefOf, member, referencesMembers, references_edges,
    references_stream, childRefs]

/-- A node its writer made whose text reads back. -/
def Good (caller : String) (hash : Hash) (write : NodeWrite) : Prop :=
  ∃ node, Made caller hash node write ∧
    decodeRecord .historyNode (encodeRecord .historyNode (payloadOf caller node)) =
      .ok (payloadOf caller node)

theorem good_known {write : NodeWrite} (good : Good founder hash write) (valid : write.ref.Valid)
    {observe : ObjectObservations}
    (held : observe (objectKey (.record write.ref)) = .bytes write.bytes) :
    KnownOk hash observe write.item := by
  obtain ⟨node, made, reads⟩ := good
  refine ⟨rfl, held, .record .historyNode (payloadOf founder node), ?_, ?_⟩
  · show readObject hash (.record write.ref) (.bytes write.bytes) = _
    rw [made.digest] at valid ⊢
    rw [made.bytes]
    have okay : (ObjectRef.record (recordRef hash .historyNode (payloadOf founder node))).Valid :=
      valid
    unfold readObject
    simp only [okay, not_true_eq_false, ↓reduceIte]
    simp only [recordRef, ObjectRef.bytes, ObjectRef.digest, ne_eq, not_true_eq_false, ↓reduceIte,
      reads, Except.map]
  · exact (node_edges node).trans made.edges.symm

theorem known_keeps {data after : CandidateData} (keeps : Keeps data after) {item : LiveNew}
    (known : KnownOk hash data.observe item) : KnownOk hash after.observe item :=
  ⟨known.1, keeps _ _ known.2.1, known.2.2⟩

theorem spine_good (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder))
    {directory : Directory} {writes : List NodeWrite}
    (spine : Spine founder hash directory writes) : directory.Valid → directory.stream.Valid →
    directory.blocks ≤ maxNumber → ∀ write ∈ writes, Good founder hash write := by
  induction spine with
  | leaf made =>
    intro valid streamValid bounded write inside
    have reads := directory_reads callerValid valid streamValid bounded
    rw [← payloadOf_edges] at reads
    rw [List.mem_singleton.mp inside]
    exact ⟨_, made, reads⟩
  | branch lastAt below made ih =>
    intro valid streamValid bounded write inside
    have reads := directory_reads callerValid valid streamValid bounded
    rw [← payloadOf_edges] at reads
    obtain ⟨lastValid, lastStream, lastBound, -⟩ := last_facts valid streamValid bounded lastAt
    rcases List.mem_append.mp inside with older | last
    · exact ih lastValid lastStream lastBound write older
    · rw [List.mem_singleton.mp last]
      exact ⟨_, made, reads⟩

theorem puts_facts : ∀ {writes : List NodeWrite} {data after : CandidateData},
    writes.foldlM put data = .ok after → (∀ write ∈ writes, Good founder hash write) →
    Keeps data after ∧ ∀ write ∈ writes, KnownOk hash after.observe write.item
  | [], data, after, ran, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨keeps_refl _, by simp⟩
  | write :: rest, data, after, ran, good => by
    rw [List.foldlM_cons] at ran
    obtain ⟨middle, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨keeps, known⟩ := puts_facts ran fun other inside =>
      good other (List.mem_cons_of_mem _ inside)
    unfold put CandidateData.putText at first
    split at first
    · cases first
    · next valid =>
      have held : middle.observe (objectKey (.record write.ref)) = .bytes write.bytes := by
        rw [FvapiProof.Store.Startup.insert_object_observe _ _ _ _ first]
        simp
      refine ⟨keeps_trans (insertObject_keeps first) keeps, ?_⟩
      intro other inside
      rcases List.mem_cons.mp inside with rfl | later
      · exact known_keeps keeps (good_known (good _ List.mem_cons_self)
          (Classical.not_not.mp valid) held)
      · exact known other later

/-! ### The loop over a stream's items -/

/-- Two steps end alike: the same error, or related states. -/
def Same {ε σ τ : Type} (R : σ → τ → Prop) (first : Except ε (ForInStep σ))
    (second : Except ε (ForInStep τ)) : Prop :=
  (∃ e, first = .error e ∧ second = .error e) ∨
    ∃ s t, first = .ok (.yield s) ∧ second = .ok (.yield t) ∧ R s t

theorem same_bind {ε α σ τ : Type} {R : σ → τ → Prop} (x : Except ε α)
    {f : α → Except ε (ForInStep σ)} {g : α → Except ε (ForInStep τ)}
    (each : ∀ a, x = .ok a → Same R (f a) (g a)) : Same R (x >>= f) (x >>= g) := by
  cases x with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok a => exact each a rfl

theorem loop_same {α σ τ ε γ δ : Type} {R : σ → τ → Prop} {f : α → σ → Except ε (ForInStep σ)}
    {g : α → τ → Except ε (ForInStep τ)} {kS : σ → Except ε γ} {kT : τ → Except ε δ} {m : γ → δ}
    {Q : γ → Prop} (step : ∀ a s t, R s t → Same R (f a s) (g a t))
    (fin : ∀ s t, R s t → (kS s).map m = kT t ∧ ∀ c, kS s = .ok c → Q c) :
    ∀ {xs : List α} {s : σ} {t : τ}, R s t →
      (forIn xs s f >>= kS).map m = forIn xs t g >>= kT ∧
        ∀ c, (forIn xs s f >>= kS) = .ok c → Q c
  | [], s, t, start => by
    simp only [List.forIn_nil, pure_bind]
    exact fin s t start
  | a :: rest, s, t, start => by
    simp only [List.forIn_cons, bind_assoc]
    rcases step a s t start with ⟨e, first, second⟩ | ⟨s', t', first, second, next⟩
    · rw [first, second]
      exact ⟨rfl, fun c ran => by cases ran⟩
    · rw [first, second]
      exact loop_same step fin next

theorem appendItemsRenewed_spec (shape : FvapiSpec.Store.Formats.HashShape hash)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {generation : Nat}
    {initial : CandidateData} {old : Head} {stored : Bool} {values : List Value}
    (valid : old.Valid) (certified : stored = true → HeadStored hash founder initial old) :
    (Fvapi.Store.appendItemsRenewed founder hash generation initial old stored values).map
        (fun out => (out.1, out.2.1, out.2.2.1)) =
      Fvapi.Store.appendItemsSpine founder hash generation initial old stored values ∧
    ∀ out, Fvapi.Store.appendItemsRenewed founder hash generation initial old stored values =
      .ok out → ∀ write ∈ out.2.2.2, KnownOk hash out.1.observe write.item := by
  unfold Fvapi.Store.appendItemsRenewed Fvapi.Store.appendItemsSpine
  dsimp only
  refine loop_same (R := fun (s : CandidateData × Head × Bool × List NodeWrite)
      (t : CandidateData × Head × Bool) => t = (s.1, s.2.1, s.2.2.1) ∧ SpineStep hash founder t ∧
        ∀ write ∈ s.2.2.2, KnownOk hash s.1.observe write.item) ?_ ?_
    ⟨rfl, ⟨valid, certified⟩, by simp⟩
  · rintro items ⟨data, head, flag, written⟩ _ ⟨rfl, ⟨headValid, storedAt⟩, known⟩
    dsimp only at headValid storedAt known ⊢
    refine same_bind _ ?_
    rintro ⟨withSegment, segment⟩ putAt
    have keepSegment := putRecord_keeps putAt
    dsimp only
    rw [appendDirectory_single]
    cases flag with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases appended : Fvapi.Store.appendBlock founder hash head
          { stream := head.stream,
            range := { first := head.count + 1, last := head.count + items.length,
                       count := items.length },
            ref := segment } with
      | error e => exact .inl ⟨_, rfl, rfl⟩
      | ok next =>
        simp only [pure_bind]
        cases rootAt : next.root with
        | none => exact .inl ⟨_, rfl, rfl⟩
        | some directory =>
          dsimp only
          refine same_bind _ ?_
          intro after ran
          refine .inr ⟨_, _, rfl, rfl, rfl, ⟨appendBlock_valid shape callerValid headValid appended,
            fun _ => ⟨by simp [rootAt], fun d member => ?_⟩⟩, fun write inside =>
              known_keeps (keeps_trans keepSegment (prepareDirectory_keeps ran))
                (known write inside)⟩
          dsimp only at member ⊢
          rw [rootAt, Option.mem_def, Option.some.injEq] at member
          subst member
          exact writeDirectory_stored 8 _ _ _ ran
    | true =>
      simp only [↓reduceIte]
      obtain ⟨same, spineOf⟩ := renewDirectory_spec (caller := founder) (hash := hash) head
        { stream := head.stream,
          range := { first := head.count + 1, last := head.count + items.length,
                     count := items.length },
          ref := segment } fun root rootAt => head_root_valid headValid root rootAt
      cases made : renewDirectory founder hash head
          { stream := head.stream,
            range := { first := head.count + 1, last := head.count + items.length,
                       count := items.length },
            ref := segment } with
      | error e =>
        rw [made] at same
        rw [← same]
        exact .inl ⟨_, rfl, rfl⟩
      | ok result =>
        obtain ⟨next, writes⟩ := result
        rw [made] at same
        have appended := same.symm
        simp only [Except.map] at appended
        obtain ⟨root, rootAt, spine⟩ := spineOf next writes made
        have nextValid := appendBlock_valid shape callerValid headValid appended
        have rootFacts : root.Valid ∧ root.stream.Valid ∧ root.blocks ≤ maxNumber := by
          obtain ⟨streamValid, empty | ⟨found, foundAt, rootValid, sameStream, -, -⟩⟩ := nextValid
          · rw [rootAt] at empty
            exact absurd empty.1 (by simp)
          · rw [rootAt, Option.some.injEq] at foundAt
            subst foundAt
            exact ⟨rootValid.1, sameStream ▸ streamValid, rootValid.2.2.1⟩
        obtain ⟨rootValid, rootStream, rootBound⟩ := rootFacts
        have puts := spine_write callerValid spine rootValid rootStream rootBound 8
          (by have := valid_level rootValid; omega) withSegment
        rw [appended]
        simp only [pure_bind, rootAt]
        show Same _ (writes.foldlM put withSegment >>= _)
          (Fvapi.Store.writeSpine founder hash 8 withSegment root >>= _)
        rw [puts]
        refine same_bind _ ?_
        intro after ran
        obtain ⟨keepPuts, knownPuts⟩ := puts_facts ran
          (spine_good callerValid spine rootValid rootStream rootBound)
        obtain ⟨found, foundAt, spineOk⟩ := appendBlock_spine appended fun r member =>
          ⟨nodeStored_keeps keepSegment ((storedAt rfl).2 r member),
            head_root_valid headValid r member⟩
        rw [rootAt, Option.some.injEq] at foundAt
        subst foundAt
        have frozen : prepareDirectory founder hash withSegment root = .ok after := by
          rw [← prepareSpine_eq spineOk]
          exact puts.trans ran
        refine .inr ⟨_, _, rfl, rfl, rfl, ⟨nextValid, fun _ => ⟨by simp [rootAt],
          fun d member => ?_⟩⟩, ?_⟩
        · dsimp only at member ⊢
          rw [rootAt, Option.mem_def, Option.some.injEq] at member
          subst member
          exact writeDirectory_stored 8 _ _ _ frozen
        · intro write inside
          rcases List.mem_append.mp inside with now | before
          · exact knownPuts write now
          · exact known_keeps (keeps_trans keepSegment keepPuts) (known write before)
  · rintro ⟨data, head, flag, written⟩ _ ⟨rfl, -, known⟩
    exact ⟨rfl, fun c ran => by cases ran; exact known⟩

theorem renew_bind {γ : Type} (shape : FvapiSpec.Store.Formats.HashShape hash)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {generation : Nat}
    {initial : CandidateData} {old : Head} {stored : Bool} {values : List Value}
    {kR : CandidateData × Head × Bool × List NodeWrite → Except ReadError γ}
    {kS : CandidateData × Head × Bool → Except ReadError γ} (valid : old.Valid)
    (certified : stored = true → HeadStored hash founder initial old)
    (each : ∀ data head flag written, Keeps initial data →
      (∀ write ∈ written, KnownOk hash data.observe write.item) →
      kR (data, head, flag, written) = kS (data, head, flag)) :
    Fvapi.Store.appendItemsRenewed founder hash generation initial old stored values >>= kR =
      Fvapi.Store.appendItemsSpine founder hash generation initial old stored values >>= kS := by
  obtain ⟨same, known⟩ := appendItemsRenewed_spec (generation := generation) (values := values)
    shape callerValid valid certified
  cases ran : Fvapi.Store.appendItemsRenewed founder hash generation initial old stored values with
  | error e =>
    rw [ran] at same
    rw [← same]
    rfl
  | ok out =>
    obtain ⟨data, head, flag, written⟩ := out
    rw [ran] at same
    have spine := same.symm
    simp only [Except.map] at spine
    rw [spine]
    exact each data head flag written
      (appendItemsSpine_keeps shape callerValid valid certified spine) (known _ ran)

/-! ### The last step -/

theorem finishRenewed_eq {state : State} {data : CandidateData} {layout : RootLayout}
    {before : SealedRoot} {written : List NodeWrite} {now : Nat}
    (exact : LiveExact hash before.data.observe before.live before.reference)
    (keeps : Keeps before.data data)
    (known : ∀ write ∈ written, KnownOk hash data.observe write.item) :
    Fvapi.Store.finishRenewed founder hash state data layout before written now =
      Fvapi.Store.finishLive founder hash state data layout
        (some (before.reference, before.live)) now := by
  unfold Fvapi.Store.finishRenewed Fvapi.Store.finishLive
  by_cases same : founder = state.founder
  case neg => simp only [ne_eq, same, not_false_eq_true, ↓reduceIte]; rfl
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte, Option.map_some, Option.getD_some]
  apply bind_congr_ok
  rintro ⟨after, reference⟩ putAt
  have keepPut := putRecord_keeps putAt
  dsimp only
  obtain ⟨rank, sound⟩ := exact_sound exact
  have agrees := traverseRenewed_agrees (hash := hash) (observe := after.observe)
    (share := after.shareRef) (live := before.live) (known := written.map fun write =>
      before.live.renewal write.item (write.old.map fun old => objectKey (.record old)))
    (FvapiProof.Store.Texts.shareRef_eq after) (fun key entry held => own_edges sound held) (by
      intro renewal inside
      obtain ⟨write, member, rfl⟩ := List.mem_map.mp inside
      obtain ⟨okay, item⟩ := renewal_ok before.live write.item
        (write.old.map fun old => objectKey (.record old))
      rw [item]
      exact ⟨known_keeps keepPut (known write member), okay⟩)
    addressKeyBudget {} [.enter (.record reference)] [.enter (.record reference)] []
    (Thin.refl _ _) (by simp)
  obtain ⟨sameEnd, sameFound, okay⟩ := agrees
  simp only [List.map_nil] at sameEnd sameFound
  cases walked : traverseLive hash after.observe before.live addressKeyBudget {}
      [.enter (.record reference)] [] with
  | mk loaded found =>
  rw [walked] at sameEnd sameFound
  cases renewed : traverseRenewed hash after.observe after.shareRef before.live
      (written.map fun write =>
        before.live.renewal write.item (write.old.map fun old => objectKey (.record old)))
      addressKeyBudget {} [.enter (.record reference)] [] with
  | mk loaded' found' =>
  rw [renewed] at sameEnd sameFound okay
  simp only at sameEnd sameFound okay
  subst sameEnd
  subst sameFound
  cases loaded' with
  | error e => rfl
  | ok fast =>
    obtain ⟨final, reads, keys, -, start, kept⟩ := walk_facts (hash := hash)
      (root := { before with data := after, reference := reference }) (candidate := before.data)
      exact (keeps_refl _) (keeps_trans keeps keepPut) walked
    have live := advance_renewed start okay kept
    simp only [bind, Except.bind, pure, Except.pure, live, List.map_map]
    rfl

/-- The shipped seal = `sealBatchPoints`: the same root, or the same first error. -/
theorem sealBatchRenewed_eq (shape : FvapiSpec.Store.Formats.HashShape hash)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (spine : SpineInv hash before)
    (exact : LiveExact hash before.data.observe before.live before.reference)
    (keeps : Keeps before.data candidate) :
    sealBatchRenewed founder hash limits before state candidate now =
      sealBatchPoints founder hash limits before state candidate now := by
  obtain ⟨⟨validA, validR, validAn, validC⟩, storedA, storedR, storedAn, storedC⟩ := spine
  unfold sealBatchRenewed sealBatchPoints sealBatchA3 sealBatchChunksSized sealBatchChunksCore
  dsimp only
  rw [map_bind', map_bind', map_bind']
  refine renew_bind shape callerValid validA (certified_stored storedA keeps) ?_
  intro data1 authority flagA first keepA knownA
  have keep1 := keeps_trans keeps keepA
  dsimp only
  rw [map_bind', map_bind', map_bind']
  refine renew_bind shape callerValid validR (certified_stored storedR keep1) ?_
  intro data2 requests flagR second keepR knownR
  have keep2 := keeps_trans keep1 keepR
  dsimp only
  rw [map_bind', map_bind', map_bind']
  refine renew_bind shape callerValid validAn (certified_stored storedAn keep2) ?_
  intro data3 answers flagAn third keepAn knownAn
  have keep3 := keeps_trans keep2 keepAn
  dsimp only
  rw [map_bind', map_bind', map_bind']
  refine renew_bind shape callerValid validC (certified_stored storedC keep3) ?_
  intro data4 changes flagC fourth keepC knownC
  have keep4 := keeps_trans keep3 keepC
  dsimp only
  rw [map_bind', map_bind', map_bind']
  apply bind_congr_ok
  rintro ⟨data5, views, chunks⟩ viewsRan
  have keepV := K2Sizes.refreshViewsCore_keeps viewsRan
  dsimp only at keepV ⊢
  have known : ∀ write ∈ first ++ second ++ third ++ fourth,
      KnownOk hash data5.observe write.item := by
    intro write inside
    simp only [List.mem_append] at inside
    rcases inside with ((one | two) | three) | four
    · exact known_keeps (keeps_trans keepR (keeps_trans keepAn (keeps_trans keepC keepV)))
        (knownA write one)
    · exact known_keeps (keeps_trans keepAn (keeps_trans keepC keepV)) (knownR write two)
    · exact known_keeps (keeps_trans keepC keepV) (knownAn write three)
    · exact known_keeps keepV (knownC write four)
  rw [finishRenewed_eq exact (keeps_trans keep4 keepV) known]
  cases Fvapi.Store.finishLive founder hash state data5
    ⟨authority, requests, answers, changes, views⟩ (some (before.reference, before.live)) now <;>
    rfl

/-- The shipped seal over an installed root. -/
theorem seal_shipped (shape : FvapiSpec.Store.Formats.HashShape hash) {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (inv : G4Step.RootInv hash before) (keeps : Keeps before.data candidate) :
    sealBatchRenewed before.state.founder hash limits before state candidate now =
      sealBatchPoints before.state.founder hash limits before state candidate now :=
  sealBatchRenewed_eq shape (G4Step.founder_token inv.valid) inv.spine inv.live keeps

end FvapiProof.Store.RenewSeal
