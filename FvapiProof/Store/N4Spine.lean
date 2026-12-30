import FvapiProof.Store.N6Seal
import FvapiProof.Store.AppendTop
import FvapiProof.Store.LiveStartup
import FvapiProof.Store.LivePin
import FvapiProof.Store.Formats.HistoryAt
import FvapiProof.Store.SurfacePrivate
import Fvapi.Store.Seal

open private Fvapi.Store.writeSpine from FvapiRef.Store.Prepare
open private Fvapi.Store.appendItems Fvapi.Store.appendItemsSpine Fvapi.Store.finish
  from FvapiRef.Store.Seal
open private Fvapi.Store.appendBlock Fvapi.Store.appendNode Fvapi.Store.leaf Fvapi.Store.branch
  from Fvapi.Store.History
open private Fvapi.Store.insertObject Fvapi.Store.objectAddress Fvapi.Store.CandidateData.objects
  from Fvapi.Store.Candidates
open private Fvapi.Store.Startup.reconstruct Fvapi.Store.Startup.history
  from FvapiRef.Store.Startup

/-! Store walks SW-N4: the spine writer = the frozen directory writer on every directory a
one-block append produces from a stored, valid head. `NodeOk` = writing one node's payload is a
no-op returning its own reference (its canonical bytes held at that key); `NodeStored` = every node
of a tree is `NodeOk`. The frozen writer is then a no-op on a stored valid subtree at any fuel above
its level, so the spine writer, which skips exactly the subtrees the append reused, computes the
same candidate or first error. Seal level: `sealBatchSpine` = `sealBatchIdx` with the flags
cleared, under `SpineInv` (valid layout heads; each true flag's head stored in the root's data under
its founder at literal sha256) + `Keeps before.data candidate`; `SpineInv` survives the seal and
holds at genesis. Driver binding (both `sealBatchIdx` entrances) = review row SW-K1 G4. -/
namespace FvapiProof.Store.N4Spine

open Fvapi.Store Fvapi.Json FvapiProof.Store.LiveSeal

variable {hash : Fvapi.Store.Hash}

/-! ### `Except` plumbing -/

theorem bind_congr_ok {ε α β : Type} {x : Except ε α} {f g : α → Except ε β}
    (same : ∀ a, x = .ok a → f a = g a) : x >>= f = x >>= g := by
  cases hx : x with
  | error e => rfl
  | ok a => exact same a hx

theorem map_bind' {ε α β γ : Type} (m : β → γ) (x : Except ε α) (k : α → Except ε β) :
    (x >>= k).map m = x >>= fun a => (k a).map m := by
  cases x <;> rfl

theorem bind_map' {ε α β γ : Type} (m : α → β) (x : Except ε α) (k : β → Except ε γ) :
    x.map m >>= k = x >>= fun a => k (m a) := by
  cases x <;> rfl

theorem map_eq_bind {ε α β : Type} (m : α → β) (x : Except ε α) :
    x.map m = x >>= fun a => pure (m a) := by
  cases x <;> rfl

/-! ### The per-node witness -/

/-- The payload `writeDirectory` writes for one node. -/
def payloadOf (founder : String) (directory : Directory) : Value :=
  Value.object [("caller_id", .str founder),
    ("stream", streamValue directory.stream), ("level", .int directory.level),
    ("first", .int directory.range.first), ("last", .int directory.range.last),
    ("count", .int directory.range.count), ("blocks", .int directory.blocks),
    ("children", .arr directory.childrenValue)]

/-- Writing this node's payload changes nothing and returns its own reference: the computed
history-node reference = the node ref, it is valid, the bytes decode, and the candidate holds them
at that key. -/
def NodeOk (founder : String) (hash : Hash) (data : CandidateData) (directory : Directory) :
    Prop :=
  data.putRecord hash .historyNode (payloadOf founder directory) = .ok (data, directory.ref.erase)

/-- Every node of the tree is `NodeOk` (the tree's canonical writer bytes are all held). -/
inductive NodeStored (founder : String) (hash : Hash) (data : CandidateData) : Directory → Prop
  | leaf {ref stream summary blocks} :
      NodeOk founder hash data (.leaf ref stream summary blocks) →
      NodeStored founder hash data (.leaf ref stream summary blocks)
  | branch {ref stream summary level blocks children} :
      NodeOk founder hash data (.branch ref stream summary level blocks children) →
      (∀ child ∈ children, NodeStored founder hash data child) →
      NodeStored founder hash data (.branch ref stream summary level blocks children)

/-- `putRecord`'s computed reference for a payload. -/
def recordRef (hash : Hash) (kind : Kind) (payload : Value) : AnyRecordRef :=
  ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).size⟩

theorem putRecord_held {data after : CandidateData} {hash : Hash} {kind : Kind}
    {payload : Value} {reference : AnyRecordRef}
    (stored : data.putRecord hash kind payload = .ok (after, reference)) :
    reference = recordRef hash kind payload ∧ reference.Valid ∧
      (∃ value, decodeRecord kind (encodeRecord kind payload) = .ok value) ∧
      after.observe (objectKey (.record reference)) = .bytes (encodeRecord kind payload) := by
  unfold CandidateData.putRecord at stored
  dsimp only at stored
  rw [BuiltRecord.decodeBuilt_eq] at stored
  split at stored
  next invalid =>
    change (Except.error (.corrupt .reference) : Except ReadError (CandidateData × AnyRecordRef)) =
      .ok (after, reference) at stored
    cases stored
  next valid =>
    change Except.bind (decodeRecord kind (encodeRecord kind payload)) (fun _ =>
      (Fvapi.Store.insertObject data
        (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).size⟩)
        (encodeRecord kind payload)).map (fun result =>
          (result, (⟨kind, hash (encodeRecord kind payload),
            (encodeRecord kind payload).size⟩ : AnyRecordRef)))) =
      .ok (after, reference) at stored
    cases decoded : decodeRecord kind (encodeRecord kind payload) with
    | error error => rw [decoded] at stored; cases stored
    | ok value =>
      simp only [decoded, Except.bind] at stored
      cases inserted : Fvapi.Store.insertObject data
          (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).size⟩)
          (encodeRecord kind payload) with
      | error error => rw [inserted] at stored; cases stored
      | ok result =>
        rw [inserted] at stored
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at stored
        obtain ⟨rfl, rfl⟩ := stored
        refine ⟨rfl, Classical.not_not.mp valid, ⟨value, rfl⟩, ?_⟩
        rw [FvapiProof.Store.Startup.insert_object_observe _ _ _ _ inserted]
        simp

theorem putRecord_of_held {data : CandidateData} {hash : Hash} {kind : Kind} {payload : Value}
    (valid : (recordRef hash kind payload).Valid)
    (decodes : ∃ value, decodeRecord kind (encodeRecord kind payload) = .ok value)
    (held : data.observe (objectKey (.record (recordRef hash kind payload))) =
      .bytes (encodeRecord kind payload)) :
    data.putRecord hash kind payload = .ok (data, recordRef hash kind payload) := by
  obtain ⟨value, decoded⟩ := decodes
  have found : (Fvapi.Store.CandidateData.objects data).get?
      (Fvapi.Store.objectAddress (objectKey (.record (recordRef hash kind payload)))) =
      some (encodeRecord kind payload) := by
    unfold CandidateData.observe at held
    cases lookup : (Fvapi.Store.CandidateData.objects data).get?
        (Fvapi.Store.objectAddress (objectKey (.record (recordRef hash kind payload)))) with
    | none => rw [lookup] at held; cases held
    | some bytes =>
      rw [lookup] at held
      simp only [Option.map_some, Option.getD_some, SourceRead.bytes.injEq] at held
      rw [held]
  have inserted : Fvapi.Store.insertObject data (.record (recordRef hash kind payload))
      (encodeRecord kind payload) = .ok data := by
    unfold Fvapi.Store.insertObject
    simp only [found, ↓reduceIte]
  unfold recordRef at valid inserted ⊢
  unfold CandidateData.putRecord
  simp only [BuiltRecord.decodeBuilt_eq, valid, not_true_eq_false, ↓reduceIte, decoded, inserted,
    bind, Except.bind]
  try rfl

theorem putRecord_idem {data after : CandidateData} {hash : Hash} {kind : Kind}
    {payload : Value} {reference : AnyRecordRef}
    (stored : data.putRecord hash kind payload = .ok (after, reference)) :
    after.putRecord hash kind payload = .ok (after, reference) := by
  obtain ⟨same, valid, decodes, held⟩ := putRecord_held stored
  subst same
  exact putRecord_of_held valid decodes held

theorem nodeOk_keeps {founder : String} {hash : Hash} {data data' : CandidateData}
    {directory : Directory} (ok : NodeOk founder hash data directory) (keeps : Keeps data data') :
    NodeOk founder hash data' directory := by
  obtain ⟨same, valid, decodes, held⟩ := putRecord_held ok
  unfold NodeOk
  rw [same] at held valid ⊢
  exact putRecord_of_held valid decodes (keeps _ _ held)

/-- `NodeOk` unpacked (contract SW-N4 `NodeStored`, per node): the computed history-node reference
of the node's canonical writer bytes = the node ref, it is valid, the bytes decode, and the
candidate holds exactly those bytes at that key. -/
theorem nodeOk_iff {founder : String} {hash : Hash} {data : CandidateData}
    {directory : Directory} :
    NodeOk founder hash data directory ↔
      directory.ref.erase = recordRef hash .historyNode (payloadOf founder directory) ∧
      directory.ref.erase.Valid ∧
      (∃ value, decodeRecord .historyNode
        (encodeRecord .historyNode (payloadOf founder directory)) = .ok value) ∧
      data.observe (objectKey (.record directory.ref.erase)) =
        .bytes (encodeRecord .historyNode (payloadOf founder directory)) := by
  constructor
  · intro ok
    exact putRecord_held ok
  · rintro ⟨same, valid, decodes, held⟩
    unfold NodeOk
    rw [same] at valid held ⊢
    exact putRecord_of_held valid decodes held

theorem nodeStored_keeps {founder : String} {hash : Hash} {data data' : CandidateData}
    (keeps : Keeps data data') {directory : Directory}
    (stored : NodeStored founder hash data directory) :
    NodeStored founder hash data' directory := by
  induction stored with
  | leaf ok => exact .leaf (nodeOk_keeps ok keeps)
  | branch ok _ ih => exact .branch (nodeOk_keeps ok keeps) ih

theorem nodeStored_kids {founder : String} {hash : Hash} {data : CandidateData}
    {ref : RecordRef .historyNode} {stream : Stream} {summary : Range} {level blocks : Nat}
    {children : List Directory}
    (stored : NodeStored founder hash data (.branch ref stream summary level blocks children)) :
    ∀ child ∈ children, NodeStored founder hash data child := by
  cases stored with
  | branch _ kids => exact kids

theorem valid_kids {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
    {level blocks : Nat} {children : List Directory}
    (valid : (Directory.branch ref stream summary level blocks children).Valid) :
    ∀ child ∈ children, child.Valid ∧ child.level + 1 = level := by
  cases valid with
  | branch _ _ _ _ _ validKids shapeKids _ _ _ _ =>
    exact fun child member => ⟨validKids child member, (shapeKids child member).2⟩

/-! ### Both writers, one step at a time -/

/-- One node's own record after its children: the shared tail of both writers. -/
def nodeStep (founder : String) (hash : Hash) (directory : Directory) (data : CandidateData) :
    Except ReadError CandidateData := do
  let (data, reference) ← data.putRecord hash .historyNode (payloadOf founder directory)
  if reference ≠ directory.ref.erase then throw (.corrupt .graph)
  return data

theorem writeDirectory_zero (founder : String) (hash : Hash) (data : CandidateData)
    (directory : Directory) :
    Fvapi.Store.writeDirectory founder hash 0 data directory = .error (.corrupt .graph) := by
  unfold Fvapi.Store.writeDirectory; rfl

theorem writeSpine_zero (founder : String) (hash : Hash) (data : CandidateData)
    (directory : Directory) :
    Fvapi.Store.writeSpine founder hash 0 data directory = .error (.corrupt .graph) := by
  unfold Fvapi.Store.writeSpine; rfl

theorem writeDirectory_succ (founder : String) (hash : Hash) (fuel : Nat) (data : CandidateData)
    (directory : Directory) :
    Fvapi.Store.writeDirectory founder hash (fuel + 1) data directory =
      (match directory with
       | .leaf _ _ _ _ => pure data
       | .branch _ _ _ _ _ children =>
         children.foldlM (fun data child => Fvapi.Store.writeDirectory founder hash fuel data child)
           data) >>= nodeStep founder hash directory := by
  cases directory <;> rfl

theorem writeSpine_succ (founder : String) (hash : Hash) (fuel : Nat) (data : CandidateData)
    (directory : Directory) :
    Fvapi.Store.writeSpine founder hash (fuel + 1) data directory =
      (match directory with
       | .leaf _ _ _ _ => pure data
       | .branch _ _ _ _ _ children => match children.getLast? with
         | none => pure data
         | some last => Fvapi.Store.writeSpine founder hash fuel data last)
        >>= nodeStep founder hash directory := by
  cases directory with
  | leaf => rfl
  | branch _ _ _ _ _ children =>
    simp only [Fvapi.Store.writeSpine]
    cases children.getLast? <;> rfl

theorem nodeStep_ok {founder : String} {hash : Hash} {data : CandidateData}
    {directory : Directory} (ok : NodeOk founder hash data directory) :
    nodeStep founder hash directory data = .ok data := by
  unfold nodeStep
  unfold NodeOk at ok
  rw [ok]
  simp only [bind, Except.bind, ne_eq, not_true_eq_false, ↓reduceIte]
  try rfl

theorem nodeStep_written {founder : String} {hash : Hash} {directory : Directory}
    {data after : CandidateData} (ran : nodeStep founder hash directory data = .ok after) :
    NodeOk founder hash after directory ∧ Keeps data after := by
  unfold nodeStep at ran
  obtain ⟨⟨stored, reference⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  dsimp only at ran
  split at ran
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · next same =>
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    have equal : reference = directory.ref.erase := Classical.not_not.mp same
    subst equal
    exact ⟨putRecord_idem put, putRecord_keeps put⟩

theorem foldlM_fixed {α : Type} {f : CandidateData → α → Except ReadError CandidateData}
    {data : CandidateData} : ∀ {items : List α}, (∀ item ∈ items, f data item = .ok data) →
      items.foldlM f data = pure data
  | [], _ => rfl
  | item :: rest, fixed => by
    rw [List.foldlM_cons, fixed item (by simp)]
    exact foldlM_fixed fun other member => fixed other (by simp [member])

/-- The frozen writer is a no-op on a stored, valid subtree with fuel above its level. -/
theorem writeDirectory_noop {founder : String} {hash : Hash} {data : CandidateData} :
    ∀ (fuel : Nat) (directory : Directory), NodeStored founder hash data directory →
      directory.Valid → directory.level < fuel →
      Fvapi.Store.writeDirectory founder hash fuel data directory = .ok data
  | 0, _, _, _, below => absurd below (Nat.not_lt_zero _)
  | fuel + 1, directory, stored, valid, below => by
    rw [writeDirectory_succ]
    cases stored with
    | leaf ok => exact nodeStep_ok ok
    | @branch ref stream summary level blocks children ok kids =>
      have shape := valid_kids valid
      have below' : level < fuel + 1 := below
      have fixed : ∀ child ∈ children, Fvapi.Store.writeDirectory founder hash fuel data child =
          .ok data := fun child member =>
        writeDirectory_noop fuel child (kids child member) (shape child member).1 (by
          have := (shape child member).2
          omega)
      show children.foldlM
          (fun data child => Fvapi.Store.writeDirectory founder hash fuel data child) data >>=
            nodeStep founder hash (.branch ref stream summary level blocks children) = .ok data
      rw [foldlM_fixed
        (f := fun data child => Fvapi.Store.writeDirectory founder hash fuel data child) fixed]
      exact nodeStep_ok ok

theorem foldlM_written {founder : String} {hash : Hash} (fuel : Nat)
    (each : ∀ data child after, Fvapi.Store.writeDirectory founder hash fuel data child =
      .ok after → NodeStored founder hash after child) :
    ∀ (kids : List Directory) (data result : CandidateData),
      kids.foldlM (fun data child => Fvapi.Store.writeDirectory founder hash fuel data child) data =
        .ok result → ∀ child ∈ kids, NodeStored founder hash result child
  | [], _, _, _ => by
    intro child member
    cases member
  | kid :: rest, data, result, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨middle, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    intro child member
    cases member with
    | head =>
      exact nodeStored_keeps (foldlM_keeps _ (fun data child after written =>
          writeDirectory_keeps founder hash fuel data child after written) rest middle result ran)
        (each data kid middle first)
    | tail _ member => exact foldlM_written fuel each rest middle result ran child member

/-- After any successful frozen write, every node of the written tree is stored. -/
theorem writeDirectory_stored {founder : String} {hash : Hash} :
    ∀ (fuel : Nat) (data : CandidateData) (directory : Directory) (after : CandidateData),
      Fvapi.Store.writeDirectory founder hash fuel data directory = .ok after →
      NodeStored founder hash after directory
  | 0, _, _, _, ran => by
    rw [writeDirectory_zero] at ran
    cases ran
  | fuel + 1, data, directory, after, ran => by
    rw [writeDirectory_succ] at ran
    obtain ⟨middle, kidsRun, node⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨ok, keepNode⟩ := nodeStep_written node
    cases directory with
    | leaf ref stream summary blocks => exact .leaf ok
    | branch ref stream summary level blocks kids =>
      dsimp only at kidsRun
      exact .branch ok fun child member => nodeStored_keeps keepNode
        (foldlM_written fuel (writeDirectory_stored fuel) kids data middle kidsRun child member)

/-! ### The spine writer = the frozen writer where every skip is a no-op -/

/-- Where the spine writer skips (every non-last child of a node it writes), the frozen writer at
the same remaining fuel is a no-op on the data both writers hold there. -/
inductive SpineOk (founder : String) (hash : Hash) (data : CandidateData) : Nat → Directory → Prop
  | zero {directory : Directory} : SpineOk founder hash data 0 directory
  | leaf {fuel : Nat} {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
      {blocks : List Block} : SpineOk founder hash data (fuel + 1) (.leaf ref stream summary blocks)
  | branch {fuel : Nat} {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
      {level blocks : Nat} {children : List Directory} :
      (∀ child ∈ children.dropLast,
        Fvapi.Store.writeDirectory founder hash fuel data child = .ok data) →
      (∀ last ∈ children.getLast?, SpineOk founder hash data fuel last) →
      SpineOk founder hash data (fuel + 1) (.branch ref stream summary level blocks children)

theorem spine_leaf {founder : String} {hash : Hash} {data : CandidateData} :
    ∀ (fuel : Nat) {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
      {blocks : List Block}, SpineOk founder hash data fuel (.leaf ref stream summary blocks)
  | 0, _, _, _, _ => .zero
  | _ + 1, _, _, _, _ => .leaf

theorem dropLast_append_of_getLast {α : Type} :
    ∀ {xs : List α} {a : α}, xs.getLast? = some a → xs.dropLast ++ [a] = xs
  | [], _, last => by simp at last
  | [x], a, last => by
    simp at last
    subst last
    rfl
  | x :: y :: rest, a, last => by
    have tail : (y :: rest).getLast? = some a := by simpa using last
    show (x :: (y :: rest).dropLast) ++ [a] = x :: y :: rest
    rw [List.cons_append, dropLast_append_of_getLast tail]

theorem spine_eq {founder : String} {hash : Hash} {data : CandidateData} {fuel : Nat}
    {directory : Directory} (spine : SpineOk founder hash data fuel directory) :
    Fvapi.Store.writeSpine founder hash fuel data directory =
      Fvapi.Store.writeDirectory founder hash fuel data directory := by
  induction spine with
  | zero =>
    rw [writeSpine_zero, writeDirectory_zero]
  | leaf =>
    rw [writeSpine_succ, writeDirectory_succ]
    try rfl
  | @branch fuel ref stream summary level blocks children skip _ ih =>
    rw [writeSpine_succ, writeDirectory_succ]
    congr 1
    show (match children.getLast? with
        | none => pure data
        | some last => Fvapi.Store.writeSpine founder hash fuel data last) =
      children.foldlM (fun data child => Fvapi.Store.writeDirectory founder hash fuel data child)
        data
    cases lastAt : children.getLast? with
    | none =>
      have empty : children = [] := List.getLast?_eq_none_iff.mp lastAt
      subst empty
      rfl
    | some final =>
      obtain ⟨init, rfl⟩ : ∃ init, children = init ++ [final] :=
        ⟨children.dropLast, (dropLast_append_of_getLast lastAt).symm⟩
      have skipInit : ∀ child ∈ init,
          Fvapi.Store.writeDirectory founder hash fuel data child = .ok data := by
        intro child member
        exact skip child (by simpa using member)
      rw [List.foldlM_append, foldlM_fixed
        (f := fun data child => Fvapi.Store.writeDirectory founder hash fuel data child) skipInit]
      simp only [pure_bind, List.foldlM_cons, List.foldlM_nil, bind_pure]
      exact ih final (by simp)

theorem prepareSpine_eq {founder : String} {hash : Hash} {data : CandidateData}
    {directory : Directory} (spine : SpineOk founder hash data 8 directory) :
    prepareSpine founder hash data directory = prepareDirectory founder hash data directory :=
  spine_eq spine

/-! ### One-block appends produce that shape -/

theorem mem_of_getLast {α : Type} {xs : List α} {a : α} (last : xs.getLast? = some a) :
    a ∈ xs := by
  rw [← dropLast_append_of_getLast last]
  simp

theorem mem_of_mem_dropLast' {α : Type} {xs : List α} {a : α} (member : a ∈ xs.dropLast) :
    a ∈ xs := by
  first
  | exact List.mem_of_mem_dropLast member
  | exact List.dropLast_subset xs member
  | exact List.dropLast_subset _ member

theorem valid_level {directory : Directory} (valid : directory.Valid) : directory.level ≤ 7 := by
  cases valid with
  | leaf _ _ _ _ _ => simp [Directory.level]
  | branch _ _ levelLe _ _ _ _ _ _ _ _ => exact levelLe

theorem head_root_valid {head : Head} (valid : head.Valid) : ∀ d ∈ head.root, d.Valid := by
  intro d member
  obtain ⟨-, empty | ⟨found, rootAt, rootValid, -⟩⟩ := valid
  · rw [empty.1] at member
    simp at member
  · rw [rootAt] at member
    simp only [Option.mem_def, Option.some.injEq] at member
    subst member
    exact rootValid.1

/-- `appendNode`'s result shape: a new first component whose skipped children are old stored
subtrees (fuel above the old level), or the old node kept beside a new sibling chain. -/
theorem appendNode_spine {founder : String} {hash : Hash} {data : CandidateData}
    {caller : String} :
    ∀ (fuel : Nat) (old : Directory) (block : Block) (next : Directory)
      (sibling : Option Directory),
      Fvapi.Store.appendNode caller hash fuel old block = .ok (next, sibling) →
      NodeStored founder hash data old → old.Valid →
      (match sibling with
       | none => ∀ F, old.level < F → SpineOk founder hash data F next
       | some added => next = old ∧ ∀ F, SpineOk founder hash data F added)
  | 0, old, block, next, sibling, ran, _, _ => by
    simp [Fvapi.Store.appendNode] at ran
  | fuel + 1, .leaf ref stream summary blocks, block, next, sibling, ran, _, _ => by
    simp only [Fvapi.Store.appendNode] at ran
    split at ran
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      intro F _
      unfold Fvapi.Store.leaf
      exact spine_leaf F
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      refine ⟨rfl, fun F => ?_⟩
      unfold Fvapi.Store.leaf
      exact spine_leaf F
  | fuel + 1, .branch ref stream summary level blocks children, block, next, sibling, ran,
      stored, valid => by
    simp only [Fvapi.Store.appendNode] at ran
    obtain ⟨lastOld, lastAt, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨⟨last, added⟩, child, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    have lastIs : children.getLast? = some lastOld := by
      unfold Fvapi.Store.require at lastAt
      cases found : children.getLast? with
      | none => rw [found] at lastAt; cases lastAt
      | some x => rw [found] at lastAt; cases lastAt; rfl
    have lastMember : lastOld ∈ children := mem_of_getLast lastIs
    have storedKids := nodeStored_kids stored
    have shapeKids := valid_kids valid
    have ih := appendNode_spine fuel lastOld block last added child (storedKids lastOld lastMember)
      (shapeKids lastOld lastMember).1
    have skipOld : ∀ F, level ≤ F → ∀ c ∈ children,
        Fvapi.Store.writeDirectory founder hash F data c = .ok data := by
      intro F below c member
      exact writeDirectory_noop F c (storedKids c member) (shapeKids c member).1
        (by have := (shapeKids c member).2; omega)
    have lastLevel : lastOld.level + 1 = level := (shapeKids lastOld lastMember).2
    cases added with
    | none =>
      dsimp only at ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      intro F below
      have below' : level < F := below
      cases F with
      | zero => exact .zero
      | succ F =>
        unfold Fvapi.Store.branch
        refine .branch ?_ ?_
        · intro c member
          rw [List.dropLast_concat] at member
          exact skipOld F (by omega) c (mem_of_mem_dropLast' member)
        · intro final member
          simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at member
          subst member
          exact ih F (by omega)
    | some added =>
      obtain ⟨lastEq, ihAdded⟩ := ih
      dsimp only at ran
      split at ran
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        intro F below
        have below' : level < F := below
        cases F with
        | zero => exact .zero
        | succ F =>
          unfold Fvapi.Store.branch
          have whole : children.dropLast ++ [lastOld] = children :=
            dropLast_append_of_getLast lastIs
          have split : children.dropLast ++ [last, added] = children ++ [added] := by
            rw [lastEq, ← whole]
            simp
          refine .branch ?_ ?_
          · intro c member
            rw [split, List.dropLast_concat] at member
            exact skipOld F (by omega) c member
          · intro final member
            rw [split] at member
            simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at member
            subst member
            exact ihAdded F
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        refine ⟨rfl, fun F => ?_⟩
        cases F with
        | zero => exact .zero
        | succ F =>
          unfold Fvapi.Store.branch
          refine .branch ?_ ?_
          · intro c member
            simp at member
          · intro final member
            simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at member
            subst member
            exact ihAdded F

theorem ite_error_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {x : Except ε α} {y : α}
    (ran : (if c then Except.error e else x) = Except.ok y) : ¬ c ∧ x = .ok y := by
  by_cases holds : c
  · simp [holds] at ran
  · simp only [holds, ↓reduceIte] at ran
    exact ⟨holds, ran⟩

/-- A successful `appendBlock` passed its guard. -/
theorem appendBlock_guard {caller : String} {head next : Head} {block : Block}
    (ran : Fvapi.Store.appendBlock caller hash head block = .ok next) :
    block.stream = head.stream ∧ block.range.first = head.count + 1 ∧ block.range.Valid ∧
      block.ref.Valid ∧ block.ref.kind = (match head.stream with
        | .checkpoint _ => .indexChunk | _ => .segment) ∧
      head.blocks + 1 ≤ maxNumber ∧ head.count + block.range.count ≤ maxNumber := by
  unfold Fvapi.Store.appendBlock at ran
  dsimp only at ran
  obtain ⟨guard, -⟩ := ite_error_ok ran
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Classical.byContradiction fun bad => guard (.inl bad)
  · exact Classical.byContradiction fun bad => guard (.inr (.inl bad))
  · exact Classical.byContradiction fun bad => guard (.inr (.inr (.inl bad)))
  · exact Classical.byContradiction fun bad => guard (.inr (.inr (.inr (.inl bad))))
  · exact Classical.byContradiction fun bad => guard (.inr (.inr (.inr (.inr (.inl bad)))))
  · exact Nat.not_lt.mp fun bad => guard (.inr (.inr (.inr (.inr (.inr (.inl bad))))))
  · exact Nat.not_lt.mp fun bad => guard (.inr (.inr (.inr (.inr (.inr (.inr bad))))))

/-- A successful `appendBlock`'s new root: a fresh leaf on an empty head, `appendNode`'s first
component, or a grown root over the kept old root and its new sibling chain. -/
theorem appendBlock_shape {caller : String} {head next : Head} {block : Block}
    (ran : Fvapi.Store.appendBlock caller hash head block = .ok next) :
    ∃ root, next.root = some root ∧
      ((head.root = none ∧ root = Fvapi.Store.leaf caller hash head.stream [block]) ∨
       ∃ old first sibling, head.root = some old ∧
         Fvapi.Store.appendNode caller hash 8 old block = .ok (first, sibling) ∧
         ((sibling = none ∧ root = first) ∨
          ∃ added, sibling = some added ∧ old.level < 7 ∧
            root = Fvapi.Store.branch caller hash head.stream (old.level + 1) [first, added])) := by
  unfold Fvapi.Store.appendBlock at ran
  dsimp only at ran
  obtain ⟨-, ran⟩ := ite_error_ok ran
  cases headRoot : head.root with
  | none =>
    rw [headRoot] at ran
    try dsimp only at ran
    cases ran
    exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  | some old =>
    rw [headRoot] at ran
    try dsimp only at ran
    cases nodeAt : Fvapi.Store.appendNode caller hash 8 old block with
    | error e =>
      rw [nodeAt] at ran
      cases ran
    | ok result =>
      rw [nodeAt] at ran
      obtain ⟨first, sibling⟩ := result
      try dsimp only at ran
      cases sibling with
      | none =>
        try dsimp only at ran
        cases ran
        exact ⟨_, rfl, .inr ⟨old, first, none, rfl, nodeAt, .inl ⟨rfl, rfl⟩⟩⟩
      | some added =>
        try dsimp only at ran
        obtain ⟨shallow, ran⟩ := ite_error_ok ran
        try dsimp only at ran
        cases ran
        exact ⟨_, rfl, .inr ⟨old, first, some added, rfl, nodeAt,
          .inr ⟨added, rfl, by omega, rfl⟩⟩⟩

/-- A one-block append from a head whose root is stored + valid yields a root the spine writer
writes exactly as the frozen writer (fuel 8 = `prepareDirectory`'s). -/
theorem appendBlock_spine {founder : String} {hash : Hash} {data : CandidateData}
    {caller : String} {head next : Head} {block : Block}
    (ran : Fvapi.Store.appendBlock caller hash head block = .ok next)
    (stored : ∀ old ∈ head.root, NodeStored founder hash data old ∧ old.Valid) :
    ∃ directory, next.root = some directory ∧ SpineOk founder hash data 8 directory := by
  obtain ⟨root, rootAt, shape⟩ := appendBlock_shape ran
  refine ⟨root, rootAt, ?_⟩
  rcases shape with ⟨-, rfl⟩ | ⟨old, first, sibling, oldAt, nodeAt, ⟨rfl, rfl⟩ |
    ⟨added, rfl, shallow, rfl⟩⟩
  · unfold Fvapi.Store.leaf
    exact spine_leaf 8
  · obtain ⟨storedOld, validOld⟩ := stored old (by simp [oldAt])
    exact appendNode_spine 8 old block root none nodeAt storedOld validOld 8
      (by have := valid_level validOld; omega)
  · obtain ⟨storedOld, validOld⟩ := stored old (by simp [oldAt])
    obtain ⟨firstEq, addedSpine⟩ :=
      appendNode_spine 8 old block first (some added) nodeAt storedOld validOld
    rw [firstEq]
    unfold Fvapi.Store.branch
    refine .branch ?_ ?_
    · intro c member
      simp at member
      subst member
      exact writeDirectory_noop 7 _ storedOld validOld shallow
    · intro final member
      simp at member
      subst member
      exact addedSpine 7

/-- `c` is a subtree of `d` (reflexive). -/
inductive Sub (c : Directory) : Directory → Prop
  | refl : Sub c c
  | child {ref : RecordRef .historyNode} {stream : Stream} {summary : Range} {level blocks : Nat}
      {children : List Directory} {d : Directory} :
      d ∈ children → Sub c d → Sub c (.branch ref stream summary level blocks children)

/-- `c` is a child the spine writer skips in `d`: a non-last child of a node on `d`'s right
spine. -/
inductive Skips : Directory → Directory → Prop
  | here {c : Directory} {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
      {level blocks : Nat} {children : List Directory} :
      c ∈ children.dropLast → Skips (.branch ref stream summary level blocks children) c
  | down {c last : Directory} {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
      {level blocks : Nat} {children : List Directory} :
      children.getLast? = some last → Skips last c →
      Skips (.branch ref stream summary level blocks children) c

theorem skips_leaf {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
    {blocks : List Block} {c : Directory} : ¬ Skips (.leaf ref stream summary blocks) c :=
  nofun

/-- Literal reuse in `appendNode`: every child the spine writer skips in a new first component is a
subtree of the old node; a new sibling chain skips nothing. -/
theorem appendNode_reuse {caller : String} :
    ∀ (fuel : Nat) (old : Directory) (block : Block) (next : Directory)
      (sibling : Option Directory),
      Fvapi.Store.appendNode caller hash fuel old block = .ok (next, sibling) →
      (match sibling with
       | none => ∀ c, Skips next c → Sub c old
       | some added => next = old ∧ ∀ c, ¬ Skips added c)
  | 0, _, _, _, _, ran => by
    simp [Fvapi.Store.appendNode] at ran
  | fuel + 1, .leaf ref stream summary blocks, block, next, sibling, ran => by
    simp only [Fvapi.Store.appendNode] at ran
    split at ran
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      intro c skips
      unfold Fvapi.Store.leaf at skips
      exact absurd skips skips_leaf
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      refine ⟨rfl, fun c skips => ?_⟩
      unfold Fvapi.Store.leaf at skips
      exact absurd skips skips_leaf
  | fuel + 1, .branch ref stream summary level blocks children, block, next, sibling, ran => by
    simp only [Fvapi.Store.appendNode] at ran
    obtain ⟨lastOld, lastAt, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨⟨last, added⟩, child, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    have lastIs : children.getLast? = some lastOld := by
      unfold Fvapi.Store.require at lastAt
      cases found : children.getLast? with
      | none => rw [found] at lastAt; cases lastAt
      | some x => rw [found] at lastAt; cases lastAt; rfl
    have lastMember : lastOld ∈ children := mem_of_getLast lastIs
    have kid : ∀ c ∈ children, Sub c (.branch ref stream summary level blocks children) :=
      fun c member => .child member .refl
    have ih := appendNode_reuse fuel lastOld block last added child
    cases added with
    | none =>
      dsimp only at ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      intro c skips
      unfold Fvapi.Store.branch at skips
      cases skips with
      | here member =>
        rw [List.dropLast_concat] at member
        exact kid c (mem_of_mem_dropLast' member)
      | down lastAt' below =>
        simp only [List.getLast?_concat, Option.some.injEq] at lastAt'
        subst lastAt'
        exact .child lastMember (ih c below)
    | some added =>
      obtain ⟨lastEq, addedClean⟩ := ih
      dsimp only at ran
      split at ran
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        intro c skips
        have whole : children.dropLast ++ [lastOld] = children := dropLast_append_of_getLast lastIs
        have split : children.dropLast ++ [last, added] = children ++ [added] := by
          rw [lastEq, ← whole]
          simp
        unfold Fvapi.Store.branch at skips
        cases skips with
        | here member =>
          rw [split, List.dropLast_concat] at member
          exact kid c member
        | down lastAt' below =>
          rw [split, List.getLast?_concat, Option.some.injEq] at lastAt'
          subst lastAt'
          exact absurd below (addedClean c)
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        refine ⟨rfl, fun c skips => ?_⟩
        unfold Fvapi.Store.branch at skips
        cases skips with
        | here member => simp at member
        | down lastAt' below =>
          simp only [List.getLast?_singleton, Option.some.injEq] at lastAt'
          subst lastAt'
          exact addedClean c below

/-- Literal reuse (contract SW-N4): every child the spine writer skips in a successful one-block
append's new root is a subtree of the appended-from head's root. -/
theorem appendBlock_reuse {caller : String} {head next : Head} {block : Block}
    (ran : Fvapi.Store.appendBlock caller hash head block = .ok next) :
    ∀ d ∈ next.root, ∀ c, Skips d c → ∃ old ∈ head.root, Sub c old := by
  obtain ⟨root, rootAt, shape⟩ := appendBlock_shape ran
  intro d member c skips
  rw [rootAt, Option.mem_def, Option.some.injEq] at member
  subst member
  rcases shape with ⟨-, rfl⟩ | ⟨old, first, sibling, oldAt, nodeAt, ⟨rfl, rfl⟩ |
    ⟨added, rfl, -, rfl⟩⟩
  · unfold Fvapi.Store.leaf at skips
    exact absurd skips skips_leaf
  · exact ⟨old, by simp [oldAt], appendNode_reuse 8 old block root none nodeAt c skips⟩
  · obtain ⟨firstEq, addedClean⟩ := appendNode_reuse 8 old block first (some added) nodeAt
    unfold Fvapi.Store.branch at skips
    cases skips with
    | here member =>
      simp at member
      subst member
      exact ⟨old, by simp [oldAt], firstEq ▸ .refl⟩
    | down lastAt below =>
      simp only [List.getLast?, List.getLast, Option.some.injEq] at lastAt
      subst lastAt
      exact absurd below (addedClean c)

/-- The frozen writer at `fuel` on `d` reaches child `c` with remaining fuel `k` where the spine
writer skips it (a non-last child of a node on `d`'s right spine): `Skips` with its fuel. -/
inductive SkipAt : Nat → Directory → Nat → Directory → Prop
  | here {fuel : Nat} {c : Directory} {ref : RecordRef .historyNode} {stream : Stream}
      {summary : Range} {level blocks : Nat} {children : List Directory} :
      c ∈ children.dropLast →
      SkipAt (fuel + 1) (.branch ref stream summary level blocks children) fuel c
  | down {fuel k : Nat} {c last : Directory} {ref : RecordRef .historyNode} {stream : Stream}
      {summary : Range} {level blocks : Nat} {children : List Directory} :
      children.getLast? = some last → SkipAt fuel last k c →
      SkipAt (fuel + 1) (.branch ref stream summary level blocks children) k c

theorem skipAt_skips {fuel k : Nat} {d c : Directory} (skip : SkipAt fuel d k c) : Skips d c := by
  induction skip with
  | here member => exact .here member
  | down lastAt _ ih => exact .down lastAt ih

/-- `SpineOk` constrains exactly the skipped children: at each, the frozen writer is a no-op at
the remaining fuel it would reach the child with. -/
theorem spineOk_skipAt {founder : String} {hash : Hash} {data : CandidateData} {fuel : Nat}
    {d : Directory} (spine : SpineOk founder hash data fuel d) :
    ∀ k c, SkipAt fuel d k c → Fvapi.Store.writeDirectory founder hash k data c = .ok data := by
  induction spine with
  | zero =>
    intro k c skip
    cases skip
  | leaf =>
    intro k c skip
    cases skip
  | branch skipHyp _ ih =>
    intro k c skip
    cases skip with
    | here member => exact skipHyp c member
    | down lastAt below => exact ih _ lastAt k c below

/-- SW-N4 per skip, together: in a successful one-block append's new root, every child the spine
writer skips (at `prepareSpine`'s fuel 8) is a subtree of the appended-from root (literal reuse)
and a frozen-writer no-op at its remaining fuel; hence `spine_eq` applies. -/
theorem appendBlock_skips {founder : String} {hash : Hash} {data : CandidateData}
    {caller : String} {head next : Head} {block : Block}
    (ran : Fvapi.Store.appendBlock caller hash head block = .ok next)
    (stored : ∀ old ∈ head.root, NodeStored founder hash data old ∧ old.Valid) :
    ∃ d, next.root = some d ∧ SpineOk founder hash data 8 d ∧
      ∀ k c, SkipAt 8 d k c →
        (∃ old ∈ head.root, Sub c old) ∧
          Fvapi.Store.writeDirectory founder hash k data c = .ok data := by
  obtain ⟨d, rootAt, spine⟩ := appendBlock_spine ran stored
  refine ⟨d, rootAt, spine, fun k c skip => ⟨?_, spineOk_skipAt spine k c skip⟩⟩
  exact appendBlock_reuse ran d (by simp [rootAt]) c (skipAt_skips skip)

theorem appendDirectory_single (caller : String) (head : Head) (block : Block) :
    appendDirectory caller hash head [block] = Fvapi.Store.appendBlock caller hash head block := by
  simp only [appendDirectory, List.foldlM_cons, List.foldlM_nil, bind_pure]

/-- A successful one-block append from a valid head yields a valid head. -/
theorem appendBlock_valid (shape : FvapiSpec.Store.Formats.HashShape hash) {caller : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) {head next : Head}
    {block : Block} (valid : head.Valid)
    (ran : Fvapi.Store.appendBlock caller hash head block = .ok next) : next.Valid := by
  obtain ⟨sameStream, first, blockRange, blockRef, kind, blocksBound, countBound⟩ :=
    appendBlock_guard ran
  obtain ⟨next', run', relation, -, -⟩ :=
    FvapiProof.Store.History.appendBlockExact shape caller callerValid head block valid
      sameStream first blockRange blockRef kind blocksBound countBound
  rw [ran] at run'
  cases run'
  obtain ⟨-, nextValid, -⟩ := relation
  exact nextValid

/-! ### Loops: the spine loop simulates the frozen loop -/

def stepMap {β γ : Type} (h : β → γ) : ForInStep β → ForInStep γ
  | .done b => .done (h b)
  | .yield b => .yield (h b)

theorem forIn_sim {α σ τ ε : Type} (π : σ → τ) (lift : τ → σ) (inv : σ → Prop)
    (f : α → σ → Except ε (ForInStep σ)) (g : α → τ → Except ε (ForInStep τ))
    (sim : ∀ a s, inv s → f a s = (g a (π s)).map (stepMap lift))
    (keep : ∀ a s step, inv s → g a (π s) = .ok step → ∃ t, step = .yield t ∧ inv (lift t))
    (proj : ∀ t, π (lift t) = t) :
    ∀ (xs : List α) (s : σ), inv s →
      forIn xs s f = (forIn xs (π s) g).map (fun r => if xs.isEmpty then s else lift r)
  | [], s, _ => rfl
  | a :: rest, s, holds => by
    rw [List.forIn_cons, List.forIn_cons, sim a s holds]
    cases hg : g a (π s) with
    | error e => rfl
    | ok step =>
      obtain ⟨t, rfl, holds'⟩ := keep a s step holds hg
      show forIn rest (lift t) f =
        (forIn rest t g).map (fun r => if (a :: rest).isEmpty then s else lift r)
      rw [forIn_sim π lift inv f g sim keep proj rest (lift t) holds', proj t]
      cases rest with
      | nil => rfl
      | cons b rest' => rfl

theorem forIn_preserves {α σ ε : Type} (inv : σ → Prop) (f : α → σ → Except ε (ForInStep σ))
    (keep : ∀ a s step, inv s → f a s = .ok step → ∃ s', step = .yield s' ∧ inv s') :
    ∀ (xs : List α) (s s' : σ), inv s → forIn xs s f = .ok s' → inv s'
  | [], s, s', holds, ran => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact holds
  | a :: rest, s, s', holds, ran => by
    rw [List.forIn_cons] at ran
    obtain ⟨step, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨mid, rfl, holdsMid⟩ := keep a s step holds first
    exact forIn_preserves inv f keep rest mid s' holdsMid ran

/-- Two loops over one list whose results feed continuations: the first (extra state, `inv`)
equals the second mapped, and every result of the first satisfies `Q`. -/
theorem loop_bridge {α σ τ ε γ δ : Type} (π : σ → τ) (lift : τ → σ) (inv : σ → Prop)
    {f : α → σ → Except ε (ForInStep σ)} {g : α → τ → Except ε (ForInStep τ)}
    {xs : List α} {s : σ} {t : τ} {kS : σ → Except ε γ} {kF : τ → Except ε δ} {m : δ → γ}
    {Q : γ → Prop}
    (st : π s = t) (start : inv s)
    (sim : ∀ a s, inv s → f a s = (g a (π s)).map (stepMap lift))
    (keep : ∀ a s step, inv s → g a (π s) = .ok step → ∃ t, step = .yield t ∧ inv (lift t))
    (proj : ∀ t, π (lift t) = t)
    (fin : ∀ r, forIn xs t g = .ok r → kS (if xs.isEmpty then s else lift r) = (kF r).map m)
    (out : ∀ s', inv s' → ∀ c, kS s' = .ok c → Q c) :
    (forIn xs s f >>= kS) = (forIn xs t g >>= kF).map m ∧
      ∀ c, (forIn xs s f >>= kS) = .ok c → Q c := by
  have keepAny : ∀ a s step, inv s → f a s = .ok step → ∃ s', step = .yield s' ∧ inv s' := by
    intro a s step holds ran
    rw [sim a s holds] at ran
    obtain ⟨stepF, stepAt, mapped⟩ := FvapiProof.Store.TierB.map_eq_ok ran
    obtain ⟨t', rfl, holds'⟩ := keep a s stepF holds stepAt
    exact ⟨lift t', mapped.symm, holds'⟩
  have equation := forIn_sim π lift inv f g sim keep proj xs s start
  subst st
  refine ⟨?_, ?_⟩
  · rw [equation, bind_map', map_bind']
    apply bind_congr_ok
    intro r ran
    exact fin r ran
  · intro c ran
    obtain ⟨s', loop, final⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    exact out s' (forIn_preserves inv f keepAny xs s s' start loop) c final

/-- Writer evidence for one head: the head is nonempty and its directory is stored, node by node,
in `data` under `founder` at literal sha256 (contract SW-N4: an empty head carries no evidence). -/
abbrev HeadStored (hash : Hash) (founder : String) (data : CandidateData) (head : Head) : Prop :=
  head.root.isSome = true ∧ ∀ d ∈ head.root, NodeStored founder hash data d

theorem headStored_keeps {founder : String} {data data' : CandidateData} {head : Head}
    (stored : HeadStored hash founder data head) (keeps : Keeps data data') :
    HeadStored hash founder data' head :=
  ⟨stored.1, fun d member => nodeStored_keeps keeps (stored.2 d member)⟩

/-- An empty head never carries a set flag where the evidence predicate holds. -/
theorem headStored_empty {founder : String} {data : CandidateData} {head : Head} {flag : Bool}
    (evidence : flag = true → HeadStored hash founder data head) (empty : head.root = none) :
    flag = false := by
  cases flag with
  | false => rfl
  | true =>
    have nonempty := (evidence rfl).1
    simp [empty] at nonempty

/-- SW-N4 loop invariant: the head is valid, and while the flag is set the head carries writer
evidence (`HeadStored`) in the loop's data. -/
abbrev SpineStep (hash : Hash) (founder : String) (state : CandidateData × Head × Bool) : Prop :=
  state.2.1.Valid ∧ (state.2.2 = true → HeadStored hash founder state.1 state.2.1)

/-- Contract SW-N4 "the frozen writer … outside the proved domain (… empty head …)": under the loop
invariant an empty head's flag is false, so its append takes `prepareDirectory`. -/
theorem spineStep_empty {founder : String} {data : CandidateData} {head : Head} {stored : Bool}
    (step : SpineStep hash founder (data, head, stored)) (empty : head.root = none) :
      stored = false :=
  headStored_empty step.2 empty

/-- `appendItemsSpine` = the frozen `appendItems` at sha256, with the flag set iff some block was
appended (else the incoming flag); every result satisfies `SpineStep`. -/
theorem appendItemsSpine_spec (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {generation : Nat}
    {initial : CandidateData} {old : Head} {stored : Bool} {values : List Value}
    (valid : old.Valid)
    (certified : stored = true → HeadStored hash founder initial old) :
    Fvapi.Store.appendItemsSpine founder hash generation initial old stored values =
        (Fvapi.Store.appendItems founder hash generation initial old values).map
          (fun result => (result.1, result.2, if values.isEmpty then stored else true)) ∧
      ∀ out, Fvapi.Store.appendItemsSpine founder hash generation initial old stored values =
        .ok out → SpineStep hash founder out := by
  unfold Fvapi.Store.appendItemsSpine Fvapi.Store.appendItems
  dsimp only
  refine loop_bridge (fun s : CandidateData × Head × Bool => (s.1, s.2.1))
    (fun t : CandidateData × Head => (t.1, t.2, true)) (SpineStep hash founder)
    (s := (initial, old, stored)) (t := (initial, old)) rfl
    ⟨valid, certified⟩ ?_ ?_ (fun _ => rfl) ?_ ?_
  · rintro items ⟨d, h, b⟩ ⟨validHead, storedAt⟩
    dsimp only
    rw [map_bind']
    apply bind_congr_ok
    rintro ⟨withSegment, segment⟩ put
    dsimp only
    rw [appendDirectory_single]
    cases appended : Fvapi.Store.appendBlock founder hash h
        { stream := h.stream,
          range := { first := h.count + 1, last := h.count + items.length,
                     count := items.length },
          ref := segment } with
    | error e => rfl
    | ok next =>
      simp only [pure_bind]
      cases rootAt : next.root with
      | none => rfl
      | some directory =>
        dsimp only
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [map_bind']
          rfl
        | true =>
          obtain ⟨found, foundAt, spine⟩ := appendBlock_spine appended fun r member =>
            ⟨nodeStored_keeps (putRecord_keeps put) ((storedAt rfl).2 r member),
              head_root_valid validHead r member⟩
          rw [rootAt, Option.some.injEq] at foundAt
          subst foundAt
          rw [prepareSpine_eq spine, ite_self, map_bind']
          rfl
  · rintro items ⟨d, h, b⟩ step ⟨validHead, -⟩ ran
    dsimp only at ran
    obtain ⟨⟨withSegment, segment⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    dsimp only at ran
    rw [appendDirectory_single] at ran
    split at ran
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
    · next nextHead appended =>
      simp only [pure_bind] at ran
      split at ran
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
      · next directory rootAt =>
        obtain ⟨written, write, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
        simp only [pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        refine ⟨(written, nextHead), rfl,
          appendBlock_valid shape callerValid validHead appended, ?_⟩
        intro _
        refine ⟨by simp [rootAt], fun r member => ?_⟩
        have member' : r ∈ nextHead.root := member
        rw [rootAt] at member'
        simp only [Option.mem_def, Option.some.injEq] at member'
        subst member'
        exact writeDirectory_stored 8 withSegment directory written write
  · intro r ran
    cases values with
    | nil =>
      have empty : Fvapi.Store.partitions ([] : List Value).length ([] : List Value) = [] := rfl
      rw [empty] at ran ⊢
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      rfl
    | cons v vs =>
      have nonempty : (Fvapi.Store.partitions (v :: vs).length (v :: vs)).isEmpty = false := rfl
      simp only [nonempty, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
      try rfl
  · intro s' holds c ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact holds

theorem appendItemsSpine_keeps (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {generation : Nat}
    {initial : CandidateData} {old : Head} {stored : Bool} {values : List Value}
    (valid : old.Valid)
    (certified : stored = true → HeadStored hash founder initial old)
    {data : CandidateData} {head : Head} {flag : Bool}
    (ran : Fvapi.Store.appendItemsSpine founder hash generation initial old stored values =
      .ok (data, head, flag)) : Keeps initial data := by
  rw [(appendItemsSpine_spec shape callerValid valid certified).1] at ran
  obtain ⟨⟨d, h⟩, frozen, same⟩ := FvapiProof.Store.TierB.map_eq_ok ran
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, -, -⟩ := same
  exact appendItems_keeps frozen

/-! ### The seal -/

/-- The four layout heads are valid. -/
abbrev LayoutValid (layout : RootLayout) : Prop :=
  layout.authority.Valid ∧ layout.requests.Valid ∧ layout.answers.Valid ∧ layout.changes.Valid

/-- Each true flag: that stream's head is nonempty and its directory is stored, node by node, in the
root's own data under the root's founder at literal sha256 (`HeadStored`). -/
abbrev FlagsStored (hash : Hash) (root : SealedRoot) : Prop :=
  (root.written.authority = true → HeadStored hash root.state.founder root.data
    root.layout.authority) ∧
  (root.written.requests = true → HeadStored hash root.state.founder root.data
    root.layout.requests) ∧
  (root.written.answers = true → HeadStored hash root.state.founder root.data root.layout.answers) ∧
  (root.written.changes = true → HeadStored hash root.state.founder root.data root.layout.changes)

/-- SW-N4 writer invariant of a root a seal starts from. -/
abbrev SpineInv (hash : Hash) (root : SealedRoot) : Prop := LayoutValid root.layout ∧
    FlagsStored hash root

/-- Under `SpineInv`, every empty layout head's flag is false: its first append in a seal takes
the frozen writer (`sealBatchSpine` passes `certified && flag`). -/
theorem spineInv_empty {root : SealedRoot} (inv : SpineInv hash root) :
    (root.layout.authority.root = none → root.written.authority = false) ∧
    (root.layout.requests.root = none → root.written.requests = false) ∧
    (root.layout.answers.root = none → root.written.answers = false) ∧
    (root.layout.changes.root = none → root.written.changes = false) :=
  ⟨headStored_empty inv.2.1, headStored_empty inv.2.2.1, headStored_empty inv.2.2.2.1,
    headStored_empty inv.2.2.2.2⟩

theorem certified_stored {founder : String} {before : SealedRoot} {flag : Bool}
    {data : CandidateData} {head : Head}
    (stored : flag = true → HeadStored hash before.state.founder before.data head)
    (keeps : Keeps before.data data) :
    ((founder == before.state.founder) && flag) = true → HeadStored hash founder data head := by
  intro certified
  rw [Bool.and_eq_true, beq_iff_eq] at certified
  obtain ⟨same, flagged⟩ := certified
  subst same
  exact headStored_keeps (stored flagged) keeps

theorem finishLive_spec {founder : String} {hash : Hash} {state : State} {data : CandidateData}
    {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)} {now : Nat}
    {root : SealedRoot}
    (ran : Fvapi.Store.finishLive founder hash state data layout before now = .ok root) :
    root.state = state ∧ root.layout = layout ∧ founder = state.founder ∧ Keeps data root.data ∧
      root.written = {} := by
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
  exact ⟨rfl, rfl, same, putRecord_keeps put, rfl⟩

theorem spine_bind {γ : Type} (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {generation : Nat}
    {initial : CandidateData} {old : Head} {stored : Bool} {values : List Value}
    {kS : CandidateData × Head × Bool → Except ReadError γ}
    {kF : CandidateData × Head → Except ReadError γ}
    (valid : old.Valid)
    (certified : stored = true → HeadStored hash founder initial old)
    (cont : ∀ data head, Fvapi.Store.appendItems founder hash generation initial old values =
      .ok (data, head) →
        kS (data, head, if values.isEmpty then stored else true) = kF (data, head)) :
    Fvapi.Store.appendItemsSpine founder hash generation initial old stored values >>= kS =
      Fvapi.Store.appendItems founder hash generation initial old values >>= kF := by
  rw [(appendItemsSpine_spec shape callerValid valid certified).1, bind_map']
  apply bind_congr_ok
  rintro ⟨data, head⟩ ran
  exact cont data head ran

/-- SW-N4 refinement: under `SpineInv before` + `Keeps before.data candidate`, the spine seal is
`sealBatchIdx` at sha256 (the same first error, else the same root) with its flags cleared. -/
theorem sealBatchSpine_refines (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (inv : SpineInv hash before) (keeps : Keeps before.data candidate) :
    (sealBatchSpine founder hash limits before state candidate now).map
        (fun root => { root with written := {} }) =
      sealBatchIdx founder hash limits before state candidate now := by
  obtain ⟨⟨validA, validR, validAn, validC⟩, storedA, storedR, storedAn, storedC⟩ := inv
  unfold sealBatchSpine sealBatchIdx sealBatchLive
  dsimp only
  rw [map_bind', map_bind']
  refine spine_bind shape callerValid validA (certified_stored storedA keeps) ?_
  intro data1 authority1 ran1
  have keep1 := keeps_trans keeps (appendItems_keeps ran1)
  dsimp only
  rw [map_bind', map_bind']
  refine spine_bind shape callerValid validR (certified_stored storedR keep1) ?_
  intro data2 requests2 ran2
  have keep2 := keeps_trans keep1 (appendItems_keeps ran2)
  dsimp only
  rw [map_bind', map_bind']
  refine spine_bind shape callerValid validAn (certified_stored storedAn keep2) ?_
  intro data3 answers3 ran3
  have keep3 := keeps_trans keep2 (appendItems_keeps ran3)
  dsimp only
  rw [map_bind', map_bind']
  refine spine_bind shape callerValid validC (certified_stored storedC keep3) ?_
  intro data4 changes4 _
  dsimp only
  rw [map_bind', map_bind']
  apply bind_congr_ok
  rintro ⟨data5, views⟩ _
  dsimp only
  rw [map_bind', map_eq_bind]
  apply bind_congr_ok
  intro root rootAt
  have written := (finishLive_spec rootAt).2.2.2.2
  cases root
  simp only at written
  subst written
  rfl

/-- `SpineInv` survives the seal: the new heads are valid, and each set flag's head (written now
or carried) is stored in the new root's data under its founder. -/
theorem sealBatchSpine_inv (shape : FvapiSpec.Store.Formats.HashShape hash) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {root : SealedRoot}
    (inv : SpineInv hash before) (keeps : Keeps before.data candidate)
    (sealed : sealBatchSpine founder hash limits before state candidate now = .ok root) :
    SpineInv hash root := by
  obtain ⟨⟨validA, validR, validAn, validC⟩, storedA, storedR, storedAn, storedC⟩ := inv
  unfold sealBatchSpine at sealed
  dsimp only at sealed
  obtain ⟨⟨d1, h1, w1⟩, r1, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c1 := certified_stored (founder := founder) storedA keeps
  have s1 := (appendItemsSpine_spec shape callerValid validA c1).2 _ r1
  have k1 := keeps_trans keeps (appendItemsSpine_keeps shape callerValid validA c1 r1)
  dsimp only at sealed
  obtain ⟨⟨d2, h2, w2⟩, r2, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c2 := certified_stored (founder := founder) storedR k1
  have s2 := (appendItemsSpine_spec shape callerValid validR c2).2 _ r2
  have k12 := appendItemsSpine_keeps shape callerValid validR c2 r2
  dsimp only at sealed
  obtain ⟨⟨d3, h3, w3⟩, r3, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c3 := certified_stored (founder := founder) storedAn (keeps_trans k1 k12)
  have s3 := (appendItemsSpine_spec shape callerValid validAn c3).2 _ r3
  have k23 := appendItemsSpine_keeps shape callerValid validAn c3 r3
  dsimp only at sealed
  obtain ⟨⟨d4, h4, w4⟩, r4, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c4 := certified_stored (founder := founder) storedC (keeps_trans (keeps_trans k1 k12) k23)
  have s4 := (appendItemsSpine_spec shape callerValid validC c4).2 _ r4
  have k34 := appendItemsSpine_keeps shape callerValid validC c4 r4
  dsimp only at sealed
  obtain ⟨⟨d5, views⟩, r5, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨sealedRoot, r6, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  obtain ⟨stateEq, layoutEq, founderEq, keepFinish, -⟩ := finishLive_spec r6
  have k4end := keeps_trans (refreshViews_keeps r5) keepFinish
  have k3end := keeps_trans k34 k4end
  have k2end := keeps_trans k23 k3end
  have k1end := keeps_trans k12 k2end
  refine ⟨?_, ?_⟩
  · show LayoutValid sealedRoot.layout
    rw [layoutEq]
    exact ⟨s1.1, s2.1, s3.1, s4.1⟩
  · show (w1 = true → HeadStored hash sealedRoot.state.founder sealedRoot.data
          sealedRoot.layout.authority) ∧
      (w2 = true → HeadStored hash sealedRoot.state.founder sealedRoot.data
        sealedRoot.layout.requests) ∧
      (w3 = true → HeadStored hash sealedRoot.state.founder sealedRoot.data
        sealedRoot.layout.answers) ∧
      (w4 = true → HeadStored hash sealedRoot.state.founder sealedRoot.data
        sealedRoot.layout.changes)
    rw [layoutEq, stateEq, ← founderEq]
    exact ⟨fun flagged => headStored_keeps (s1.2 flagged) k1end,
      fun flagged => headStored_keeps (s2.2 flagged) k2end,
      fun flagged => headStored_keeps (s3.2 flagged) k3end,
      fun flagged => headStored_keeps (s4.2 flagged) k4end⟩

/-- Frozen live seal: no certified flag on its root. -/
theorem sealBatchLive_written {founder : String} {hash : Hash} {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {root : SealedRoot}
    (sealed : sealBatchLive founder hash limits before state candidate now = .ok root) :
    root.written = {} := by
  unfold sealBatchLive at sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  exact (finishLive_spec sealed).2.2.2.2

/-- Frozen indexed seal (the pre-SW-N4 driver seal, any hash): no certified flag on its root. -/
theorem sealBatchIdx_written {founder : String} {hash : Hash} {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {root : SealedRoot}
    (sealed : sealBatchIdx founder hash limits before state candidate now = .ok root) :
    root.written = {} := by
  unfold sealBatchIdx at sealed
  obtain ⟨live, liveAt, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sealed
  show live.written = {}
  exact sealBatchLive_written liveAt

/-- The frozen closing step: no certified flag on its root. -/
theorem finish_written {founder : String} {hash : Hash} {state : State} {data : CandidateData}
    {layout : RootLayout} {previous : Option AnyRecordRef} {now : Nat} {root : SealedRoot}
    (ran : Fvapi.Store.finish founder hash state data layout previous now = .ok root) :
    root.written = {} := by
  unfold Fvapi.Store.finish at ran
  dsimp only at ran
  by_cases same : founder = state.founder
  case neg =>
    simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨_, _, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  rfl

theorem sealGenesis_written {founder : String} {hash : Hash} {store : String} {now : Nat}
    {root : SealedRoot} (sealed : sealGenesis founder hash store now = .ok root) :
    root.written = {} := by
  unfold sealGenesis at sealed
  exact finish_written sealed

theorem sealBatch_written {founder : String} {hash : Hash} {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {root : SealedRoot}
    (sealed : sealBatch founder hash limits before state candidate now = .ok root) :
    root.written = {} := by
  unfold sealBatch at sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  obtain ⟨⟨_, _⟩, _, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  dsimp only at sealed
  exact finish_written sealed

theorem sealBatchMemo_written {founder : String} {hash : Hash} {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {memo memo' : DecodeMemo hash} {root : SealedRoot}
    (sealed : sealBatchMemo founder hash limits before state candidate now memo =
      .ok (root, memo')) : root.written = {} := by
  have frozen := sealBatchMemo_fst founder hash limits before state candidate now memo
  rw [sealed] at frozen
  exact sealBatch_written frozen.symm

/-! ### Where flags start: genesis, both startup routes, pins -/

theorem empty_head_valid (stream : Stream) (valid : stream.Valid) :
    (⟨stream, 0, 0, none⟩ : Head).Valid := by
  unfold Head.Valid
  exact ⟨valid, .inl ⟨rfl, rfl, rfl⟩⟩

/-- Live genesis: no certified flag on its root. -/
theorem sealGenesisLive_written {founder : String} {hash : Hash} {store : String} {now : Nat}
    {root : SealedRoot} (sealed : sealGenesisLive founder hash store now = .ok root) :
    root.written = {} := by
  unfold sealGenesisLive at sealed
  exact (finishLive_spec sealed).2.2.2.2

/-- Genesis: empty valid heads, every flag false. -/
theorem sealGenesisLive_inv {founder : String} {hash : Hash} {store : String} {now : Nat}
    {root : SealedRoot} (sealed : sealGenesisLive founder hash store now = .ok root) :
    SpineInv hash root := by
  unfold sealGenesisLive at sealed
  obtain ⟨-, layoutEq, -, -, writtenEq⟩ := finishLive_spec sealed
  refine ⟨?_, ?_⟩
  · rw [layoutEq]
    exact ⟨empty_head_valid .authority trivial, empty_head_valid .requests trivial,
      empty_head_valid .answers trivial, empty_head_valid .changes trivial⟩
  · unfold FlagsStored
    rw [writtenEq]
    exact ⟨nofun, nofun, nofun, nofun⟩

theorem reconstruct_written {hash : Hash} {limits : Limits} {current generation : Value}
    {root : AnyRecordRef} {cache : ReadCache} {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache selected =
      .ok sealed) :
    sealed.written = {} := by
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
  obtain ⟨views, -, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  rfl

/-- Startup (both routes: the model's resumed visit reaches `startup`'s result,
`startupBegin_sound`): every flag of the opened root is false. -/
theorem startup_written {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    sealed.written = {} := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  exact reconstruct_written recon

/-- A head `historyHead?` returns is valid (G4 startup entrance of `SpineInv`). -/
theorem historyHead_valid {state : State} {world : World} {head : Value} {stream : Stream}
    {selected : Head} (accepted : historyHead? state world head stream = some selected)
    (streamValid : stream.Valid) : selected.Valid := by
  by_cases headLocal : HeadLocal head
  · by_cases zero : numberAt head "count" = 0
    · have identity : (⟨stream, 0, 0, none⟩ : Head) = selected := by
        simpa [historyHead?, headLocal, zero] using accepted
      subst identity
      exact empty_head_valid stream streamValid
    · cases referenceAt : historyRef? (field head "root") with
      | none => simp [historyHead?, headLocal, zero, referenceAt] at accepted
      | some reference =>
        cases directoryAt : directoryAt? 8 world stream reference with
        | none => simp [historyHead?, headLocal, zero, referenceAt, directoryAt] at accepted
        | some directory =>
          have properties := FvapiProof.Store.Formats.directory_at_sound 8 world stream reference
            directory directoryAt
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
          obtain ⟨root, -, -, identity⟩ := checks
          subst identity
          unfold Head.Valid
          exact ⟨streamValid, .inr ⟨directory, rfl,
            (FvapiProof.Store.Formats.root_directory_valid_iff directory).mp root,
            properties.2.1, rfl, rfl⟩⟩
  · simp [historyHead?, headLocal] at accepted

theorem history_valid {state : State} {world : World} {head : Value} {stream : Stream}
    {items : List Value} {selected : Head}
    (ran : Fvapi.Store.Startup.history state world head stream items = .ok selected)
    (streamValid : stream.Valid) : selected.Valid := by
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
    · simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact historyHead_valid found streamValid
    · cases ran

/-- Startup's returned root has valid layout heads (both routes, as `startup_written`). -/
theorem reconstruct_layout {hash : Hash} {limits : Limits} {current generation : Value}
    {root : AnyRecordRef} {cache : ReadCache} {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache selected =
      .ok sealed) :
    LayoutValid sealed.layout := by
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
  obtain ⟨requests, requestsAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨answers, answersAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨changes, changesAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨views, -, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  exact ⟨history_valid authorityAt trivial, history_valid requestsAt trivial,
    history_valid answersAt trivial, history_valid changesAt trivial⟩

/-- G4 startup entrance of SW-N4 (both routes): the opened root satisfies `SpineInv`. -/
theorem startup_spineInv {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) : SpineInv
      hash sealed := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  refine ⟨reconstruct_layout recon, ?_⟩
  unfold FlagsStored
  rw [reconstruct_written recon]
  exact ⟨nofun, nofun, nofun, nofun⟩

/-- Pins clear the flags (`bindPin` installs `pinRoot`). -/
theorem pinRoot_written (root : SealedRoot) :
    (FvapiProof.Store.LivePin.pinRoot root).written = {} := rfl

end FvapiProof.Store.N4Spine
