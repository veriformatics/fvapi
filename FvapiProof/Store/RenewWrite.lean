import FvapiProof.Store.N4Spine
import FvapiProof.Store.NodeAdmissible
import FvapiProof.Store.RenewWalk

open private Fvapi.Store.insertObject from Fvapi.Store.Candidates
open private Fvapi.Store.writeSpine from FvapiRef.Store.Prepare
open private Fvapi.Store.appendBlock Fvapi.Store.appendNode Fvapi.Store.leaf Fvapi.Store.branch
  Fvapi.Store.leafWrite Fvapi.Store.branchWrite Fvapi.Store.renewNode Fvapi.Store.rangeText
  Fvapi.Store.rangeEdge Fvapi.Store.nodeRef from Fvapi.Store.History

/-! Cost close C2: `renewDirectory` = `appendDirectory` of one block with, beside it, exactly the
nodes the spine writer writes: their texts, references + children, in its order. Putting the texts
as they are = writing the spine. -/
namespace FvapiProof.Store.RenewWrite

open Fvapi.Store Fvapi.Json FvapiProof.Store.N4Spine FvapiProof.Store.NodeAdmissible
  FvapiProof.Store.RenewWalk

variable {hash : Fvapi.Store.Hash} {caller : String}

/-- The references a node's payload holds, in order. -/
def childRefs (directory : Directory) : List ObjectRef :=
  (childEdges directory).map fun edge => .record edge.object

theorem children_edges (directory : Directory) :
    directory.childrenValue = (childEdges directory).map NodeText.value := by
  cases directory with
  | leaf ref stream summary blocks =>
    simp only [Directory.childrenValue, childEdges, List.map_map]
    rfl
  | branch ref stream summary level blocks children =>
    simp only [Directory.childrenValue, childEdges, List.map_map]
    rfl

theorem payloadOf_edges (directory : Directory) : payloadOf caller directory =
    NodeText.payload caller (streamValue directory.stream) directory.level directory.range.first
      directory.range.last directory.range.count directory.blocks (childEdges directory) := by
  unfold payloadOf NodeText.payload jsonObject
  rw [children_edges]

/-- `write` = the node as its writer made it. -/
structure Made (caller : String) (hash : Hash) (node : Directory) (write : NodeWrite) : Prop where
  ref : write.ref = node.ref.erase
  digest : write.ref = recordRef hash .historyNode (payloadOf caller node)
  bytes : write.bytes = encodeRecord .historyNode (payloadOf caller node)
  edges : write.edges = childRefs node

theorem leafWrite_made (stream : Stream) (blocks : List Block) (old : Option AnyRecordRef) :
    (Fvapi.Store.leafWrite caller hash stream blocks old).1 =
        Fvapi.Store.leaf caller hash stream blocks ∧
      Made caller hash (Fvapi.Store.leaf caller hash stream blocks)
        (Fvapi.Store.leafWrite caller hash stream blocks old).2 := by
  have text : (Fvapi.Store.leafWrite caller hash stream blocks old).2.bytes = encodeRecord
      .historyNode (payloadOf caller (Fvapi.Store.leaf caller hash stream blocks)) := by
    rw [payloadOf_edges]
    exact NodeText.nodeText_exact _ _ _ _ _ _ _ _
  refine ⟨rfl, rfl, ?_, text, ?_⟩
  · unfold recordRef
    rw [← text]
    rfl
  · simp only [Fvapi.Store.leafWrite, Fvapi.Store.leaf, childRefs, childEdges, List.map_map]
    rfl

/-- Full children: their number tells their blocks. -/
theorem full_sum {full : Nat} : ∀ {kept : List Directory}, (∀ child ∈ kept, child.blocks = full) →
    (kept.map Directory.blocks).sum = kept.length * full
  | [], _ => by simp
  | child :: rest, all => by
    rw [List.map_cons, List.sum_cons, all child (by simp),
      full_sum fun d member => all d (List.mem_cons_of_mem _ member), List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The new branch as `appendNode` makes it, whose text takes each kept child's blocks from its
level. -/
theorem branchWrite_eq (stream : Stream) (level : Nat) {kept : List Directory}
    (made : List Directory) (old : Option AnyRecordRef)
    (full : ∀ child ∈ kept, child.blocks = blockCapacity (level - 1)) :
    Fvapi.Store.branchWrite caller hash stream level kept made old =
      let children := kept ++ made
      let node := Fvapi.Store.branch caller hash stream level children
      (node, ⟨node.ref.erase, Fvapi.Store.rangeText caller stream node.range level node.blocks
        (childEdges node), children.map fun child => .record child.ref.erase, old⟩) := by
  have sum : ((kept ++ made).map Directory.blocks).sum =
      kept.length * blockCapacity (level - 1) + (made.map Directory.blocks).sum := by
    rw [List.map_append, List.sum_append, full_sum full]
  have edges : (kept.map (fun child => Fvapi.Store.rangeEdge child.range
        (blockCapacity (level - 1)) child.ref.erase) ++
      made.map fun child => Fvapi.Store.rangeEdge child.range child.blocks child.ref.erase) =
      (kept ++ made).map fun child =>
        Fvapi.Store.rangeEdge child.range child.blocks child.ref.erase := by
    rw [List.map_append]
    refine congrArg (· ++ _) (List.map_congr_left fun child member => ?_)
    rw [full child member]
  simp only [Fvapi.Store.branchWrite, Fvapi.Store.branch, Fvapi.Store.nodeRef, edges, sum]
  rfl

theorem branchWrite_made (stream : Stream) (level : Nat) {kept : List Directory}
    (made : List Directory) (old : Option AnyRecordRef)
    (full : ∀ child ∈ kept, child.blocks = blockCapacity (level - 1)) :
    (Fvapi.Store.branchWrite caller hash stream level kept made old).1 =
        Fvapi.Store.branch caller hash stream level (kept ++ made) ∧
      Made caller hash (Fvapi.Store.branch caller hash stream level (kept ++ made))
        (Fvapi.Store.branchWrite caller hash stream level kept made old).2 := by
  have text : (Fvapi.Store.branchWrite caller hash stream level kept made old).2.bytes =
      encodeRecord .historyNode
        (payloadOf caller (Fvapi.Store.branch caller hash stream level (kept ++ made))) := by
    rw [payloadOf_edges, branchWrite_eq stream level made old full]
    exact NodeText.nodeText_exact _ _ _ _ _ _ _ _
  refine ⟨by rw [branchWrite_eq stream level made old full], ?_, ?_, text, ?_⟩
  · rw [branchWrite_eq stream level made old full]
  · unfold recordRef
    rw [← text, branchWrite_eq stream level made old full]
    rfl
  · rw [branchWrite_eq stream level made old full]
    simp only [Fvapi.Store.branch, childRefs, childEdges, List.map_map]
    rfl

/-- What a valid branch keeps under its rightmost child is full. -/
theorem kept_full {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
    {level blocks : Nat} {children : List Directory}
    (valid : (Directory.branch ref stream summary level blocks children).Valid) :
    ∀ child ∈ children.dropLast, child.blocks = blockCapacity (level - 1) := by
  intro child member
  cases valid with
  | branch _ _ _ _ _ _ levels _ _ packed _ =>
    rw [packed child member, ← (levels child (List.dropLast_subset _ member)).2,
      Nat.add_sub_cancel]

theorem last_valid {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
    {level blocks : Nat} {children : List Directory} {last : Directory}
    (valid : (Directory.branch ref stream summary level blocks children).Valid)
    (lastAt : children.getLast? = some last) : last.Valid := by
  cases valid with
  | branch _ _ _ _ _ all _ _ _ _ _ => exact all last (List.mem_of_getLast? lastAt)

/-- `writes` = the nodes on `directory`'s right spine, children before parents. -/
inductive Spine (caller : String) (hash : Hash) : Directory → List NodeWrite → Prop
  | leaf {ref : RecordRef .historyNode} {stream : Stream} {summary : Range} {blocks : List Block}
      {write : NodeWrite} : Made caller hash (.leaf ref stream summary blocks) write →
      Spine caller hash (.leaf ref stream summary blocks) [write]
  | branch {ref : RecordRef .historyNode} {stream : Stream} {summary : Range} {level blocks : Nat}
      {children : List Directory} {last : Directory} {writes : List NodeWrite}
      {write : NodeWrite} : children.getLast? = some last → Spine caller hash last writes →
      Made caller hash (.branch ref stream summary level blocks children) write →
      Spine caller hash (.branch ref stream summary level blocks children) (writes ++ [write])

theorem renewNode_spec : ∀ (fuel : Nat) (old : Directory) (block : Block), old.Valid →
    (Fvapi.Store.renewNode caller hash fuel old block).map (fun made => (made.1, made.2.1)) =
        Fvapi.Store.appendNode caller hash fuel old block ∧
      ∀ next sibling writes, Fvapi.Store.renewNode caller hash fuel old block =
        .ok (next, sibling, writes) → match sibling with
          | none => Spine caller hash next writes
          | some added => Spine caller hash added writes
  | 0, old, block, _ => by
    refine ⟨by simp [Fvapi.Store.renewNode, Fvapi.Store.appendNode, Except.map], ?_⟩
    intro next sibling writes ran
    simp [Fvapi.Store.renewNode] at ran
  | fuel + 1, .leaf ref stream summary blocks, block, _ => by
    simp only [Fvapi.Store.renewNode, Fvapi.Store.appendNode]
    split
    · refine ⟨rfl, ?_⟩
      intro next sibling writes ran
      cases ran
      exact .leaf (leafWrite_made _ _ _).2
    · refine ⟨rfl, ?_⟩
      intro next sibling writes ran
      cases ran
      exact .leaf (leafWrite_made _ _ _).2
  | fuel + 1, .branch ref stream summary level blocks children, block, valid => by
    simp only [Fvapi.Store.renewNode, Fvapi.Store.appendNode]
    cases lastAt : children.getLast? with
    | none => exact ⟨rfl, fun _ _ _ ran => by cases ran⟩
    | some lastOld =>
      obtain ⟨same, spine⟩ := renewNode_spec fuel lastOld block (last_valid valid lastAt)
      cases made : Fvapi.Store.renewNode caller hash fuel lastOld block with
      | error e =>
        rw [made] at same
        have failed : Fvapi.Store.appendNode caller hash fuel lastOld block = .error e := same.symm
        simp only [Fvapi.Store.require, bind, Except.bind, made, failed]
        exact ⟨rfl, fun _ _ _ ran => by cases ran⟩
      | ok result =>
        obtain ⟨last, sibling, writes⟩ := result
        rw [made] at same
        have below := spine last sibling writes made
        have appended : Fvapi.Store.appendNode caller hash fuel lastOld block =
            .ok (last, sibling) := same.symm
        simp only [Fvapi.Store.require, bind, Except.bind, made, appended]
        have full := kept_full valid
        cases sibling with
        | none =>
          obtain ⟨node, write⟩ := branchWrite_made (caller := caller) (hash := hash) stream level
            [last] (some ref.erase) full
          refine ⟨by simp only [pure, Except.pure, Except.map, node], ?_⟩
          intro next sibling' writes' ran
          cases ran
          dsimp only
          rw [node]
          exact .branch (by simp) below write
        | some added =>
          by_cases room : children.length < 128
          · obtain ⟨node, write⟩ := branchWrite_made (caller := caller) (hash := hash) stream level
              [last, added] (some ref.erase) full
            simp only [room, ↓reduceIte, pure, Except.pure]
            refine ⟨by simp only [Except.map, node], ?_⟩
            intro next sibling' writes' ran
            cases ran
            dsimp only
            rw [node]
            exact .branch (by simp) below write
          · obtain ⟨node, write⟩ := branchWrite_made (caller := caller) (hash := hash) stream level
              (kept := []) [added] none (by simp)
            simp only [room, ↓reduceIte, pure, Except.pure]
            refine ⟨by simp only [Except.map, node, List.nil_append], ?_⟩
            intro next sibling' writes' ran
            cases ran
            dsimp only
            rw [node]
            exact .branch (by simp) below write

theorem renewDirectory_spec (head : Head) (block : Block)
    (valid : ∀ root, head.root = some root → root.Valid) :
    (renewDirectory caller hash head block).map Prod.fst =
        Fvapi.Store.appendBlock caller hash head block ∧
      ∀ next writes, renewDirectory caller hash head block = .ok (next, writes) →
        ∃ root, next.root = some root ∧ Spine caller hash root writes := by
  obtain ⟨stream, count, total, root⟩ := head
  unfold renewDirectory Fvapi.Store.appendBlock
  cases stream <;> dsimp only <;> split
  all_goals try exact ⟨rfl, fun _ _ ran => by cases ran⟩
  all_goals
    cases root with
    | none =>
      refine ⟨rfl, ?_⟩
      intro next writes ran
      cases ran
      exact ⟨_, rfl, .leaf (leafWrite_made _ _ _).2⟩
    | some old =>
      obtain ⟨same, spine⟩ := renewNode_spec (caller := caller) (hash := hash) 8 old block
        (valid old rfl)
      cases made : Fvapi.Store.renewNode caller hash 8 old block with
      | error e =>
        rw [made] at same
        have failed : Fvapi.Store.appendNode caller hash 8 old block = .error e := same.symm
        simp only [bind, Except.bind, made, failed]
        exact ⟨rfl, fun _ _ ran => by cases ran⟩
      | ok result =>
        obtain ⟨next, sibling, writes⟩ := result
        rw [made] at same
        have below := spine next sibling writes made
        have appended : Fvapi.Store.appendNode caller hash 8 old block = .ok (next, sibling) :=
          same.symm
        simp only [bind, Except.bind, made, appended]
        cases sibling with
        | none =>
          refine ⟨rfl, ?_⟩
          intro next' writes' ran
          cases ran
          exact ⟨_, rfl, below⟩
        | some added =>
          by_cases deep : 7 ≤ old.level
          · simp only [deep, ↓reduceIte]
            exact ⟨rfl, fun _ _ ran => by cases ran⟩
          · simp only [deep, ↓reduceIte, pure, Except.pure]
            refine ⟨?_, ?_⟩
            · simp only [Except.map]
              rw [(branchWrite_made _ _ (kept := []) _ none (by simp)).1]
              rfl
            · intro next' writes' ran
              cases ran
              refine ⟨_, rfl, ?_⟩
              rw [(branchWrite_made _ _ (kept := []) _ none (by simp)).1]
              exact .branch (by simp) below
                (branchWrite_made _ _ (kept := []) _ none (by simp)).2

/-! ### Putting the texts = writing the spine -/

theorem nodeStep_made {node : Directory} {write : NodeWrite} (made : Made caller hash node write)
    (reads : decodeRecord .historyNode (encodeRecord .historyNode (payloadOf caller node)) =
      .ok (payloadOf caller node)) (data : CandidateData) :
    nodeStep caller hash node data = data.putText write.ref write.bytes := by
  unfold nodeStep CandidateData.putRecord CandidateData.putText
  have same : (⟨.historyNode, hash (encodeRecord .historyNode (payloadOf caller node)),
      (encodeRecord .historyNode (payloadOf caller node)).size⟩ : AnyRecordRef) = write.ref :=
    made.digest.symm
  simp only [BuiltRecord.decodeBuilt_eq, reads, same, made.bytes]
  by_cases valid : write.ref.Valid
  · simp only [valid, not_true_eq_false, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    cases Fvapi.Store.insertObject data (.record write.ref)
        (encodeRecord .historyNode (payloadOf caller node)) with
    | error e => rfl
    | ok after => simp [made.ref]
  · simp only [valid, not_false_eq_true, ↓reduceIte]
    rfl

/-- The step `appendItemsRenewed` folds over its nodes. -/
abbrev put (data : CandidateData) (write : NodeWrite) : Except ReadError CandidateData :=
  data.putText write.ref write.bytes

/-- A branch's last child under the branch's own bounds. -/
theorem last_facts {ref : RecordRef .historyNode} {stream : Stream} {summary : Range}
    {level blocks : Nat} {children : List Directory} {last : Directory}
    (valid : (Directory.branch ref stream summary level blocks children).Valid)
    (streamValid : stream.Valid) (bounded : blocks ≤ maxNumber)
    (lastAt : children.getLast? = some last) :
    last.Valid ∧ last.stream.Valid ∧ last.blocks ≤ maxNumber ∧ last.level + 1 = level := by
  have member := mem_of_getLast lastAt
  obtain ⟨lastValid, lastLevel⟩ := valid_kids valid last member
  cases valid with
  | branch _ _ _ _ _ _ shapes _ counted _ _ =>
    refine ⟨lastValid, ?_, History.directorySumBound children last member (by
      rw [← counted]
      exact bounded), lastLevel⟩
    rw [(shapes last member).1]
    exact streamValid

theorem spine_write (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    {directory : Directory} {writes : List NodeWrite} (spine : Spine caller hash directory writes) :
    directory.Valid → directory.stream.Valid → directory.blocks ≤ maxNumber →
    ∀ (fuel : Nat), directory.level < fuel → ∀ data : CandidateData,
      Fvapi.Store.writeSpine caller hash fuel data directory = writes.foldlM put data := by
  induction spine with
  | leaf made =>
    intro valid streamValid bounded fuel below data
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have reads := directory_reads callerValid valid streamValid bounded
    rw [← payloadOf_edges] at reads
    rw [writeSpine_succ]
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, pure_bind]
    exact nodeStep_made made reads data
  | @branch ref stream summary level blocks children last writes write lastAt below made ih =>
    intro valid streamValid bounded fuel levelBelow data
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have reads := directory_reads callerValid valid streamValid bounded
    rw [← payloadOf_edges] at reads
    obtain ⟨lastValid, lastStream, lastBound, lastLevel⟩ :=
      last_facts valid streamValid bounded lastAt
    rw [writeSpine_succ, List.foldlM_append]
    simp only [lastAt, List.foldlM_cons, List.foldlM_nil, bind_pure]
    rw [ih lastValid lastStream lastBound fuel (by
      simp only [Directory.level] at levelBelow
      omega) data]
    congr 1
    funext data'
    exact nodeStep_made made reads data'

end FvapiProof.Store.RenewWrite
