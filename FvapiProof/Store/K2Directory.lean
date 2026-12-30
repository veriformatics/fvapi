import FvapiProof.Store.AppendExact
import FvapiProof.Store.AppendBranch
import FvapiProof.Store.N4Spine
import FvapiProof.Store.SurfacePrivate

open private Fvapi.Store.nodeRef Fvapi.Store.leaf Fvapi.Store.branch Fvapi.Store.summary
  Fvapi.Store.appendNode Fvapi.Store.appendBlock Fvapi.Store.nodeGroups Fvapi.Store.buildLevels
  Fvapi.Store.guardBlocks Fvapi.Store.blockFits from Fvapi.Store.History
open private FvapiProof.Store.History.expectedBlockKind from FvapiProof.Store.AppendTop

/-! Store walks SW-K2 (K3): the bottom-up `buildDirectory` = the frozen `appendDirectory` fold from
the empty head, at `Except Error Head`. Route: every node either builds is canonical (made by the
smart constructors `leaf`/`branch`), and two canonical valid directories of one stream, level and
flattened block list are equal (the packed children fix the chunking). -/
namespace FvapiProof.Store.K2Directory

open Fvapi.Store

variable {hash : Fvapi.Store.Hash}

/-- A directory every node of which the smart constructors built (refs + summaries = content's). -/
inductive Canonical (hash : Hash) (caller : String) : Directory → Prop
  | leaf (stream : Stream) (blocks : List Block) :
      Canonical hash caller (Fvapi.Store.leaf caller hash stream blocks)
  | branch (stream : Stream) (level : Nat) (children : List Directory) :
      (∀ child ∈ children, Canonical hash caller child) →
      Canonical hash caller (Fvapi.Store.branch caller hash stream level children)

theorem branch_level_pos {ref : RecordRef .historyNode} {stream : Stream} {range : Range}
    {level blocks : Nat} {children : List Directory}
    (valid : (Directory.branch ref stream range level blocks children).Valid) : 0 < level := by
  cases valid with
  | branch _ positive _ _ _ _ _ _ _ _ _ => exact positive

theorem branch_children {ref : RecordRef .historyNode} {stream : Stream} {range : Range}
    {level blocks : Nat} {children : List Directory}
    (valid : (Directory.branch ref stream range level blocks children).Valid) :
    children ≠ [] ∧ (∀ child ∈ children, child.Valid ∧ child.stream = stream ∧
      child.level + 1 = level) ∧ PackedChildren children := by
  cases valid with
  | branch _ _ _ nonempty _ childValid childShape _ _ packed _ =>
    exact ⟨List.ne_nil_of_length_pos nonempty,
      fun child member => ⟨childValid child member, childShape child member⟩, packed⟩

/-- Packed children of one level with equal flattened blocks are equal, given the children's own
uniqueness (`same`): every non-last child is full, so both lists cut the blocks alike. -/
theorem children_unique {level : Nat} :
    ∀ (xs ys : List Directory), (∀ x ∈ xs, ∀ y ∈ ys, x.Valid → y.Valid →
      x.level + 1 = level → y.level + 1 = level → x.flatten = y.flatten → x = y) →
      xs ≠ [] → ys ≠ [] →
      (∀ x ∈ xs, x.Valid ∧ x.level + 1 = level) → (∀ y ∈ ys, y.Valid ∧ y.level + 1 = level) →
      PackedChildren xs → PackedChildren ys →
      xs.flatMap Directory.flatten = ys.flatMap Directory.flatten → xs = ys
  | [], _, _, empty, _, _, _, _, _, _ => absurd rfl empty
  | _, [], _, _, empty, _, _, _, _, _ => absurd rfl empty
  | x :: xs, y :: ys, same, _, _, xShape, yShape, xPacked, yPacked, flat => by
    have xValid := (xShape x (List.mem_cons_self ..)).1
    have yValid := (yShape y (List.mem_cons_self ..)).1
    have xLevel := (xShape x (List.mem_cons_self ..)).2
    have yLevel := (yShape y (List.mem_cons_self ..)).2
    have xLength := FvapiProof.Store.History.flattenLength x xValid
    have yLength := FvapiProof.Store.History.flattenLength y yValid
    have xCap := FvapiProof.Store.History.directoryCapacity x xValid
    have yCap := FvapiProof.Store.History.directoryCapacity y yValid
    have sameLevel : x.level = y.level := by omega
    simp only [List.flatMap_cons] at flat
    -- A non-last child is full; a list's remaining children each hold at least one block.
    have rest_pos : ∀ (zs : List Directory), zs ≠ [] → (∀ z ∈ zs, z.Valid) →
        0 < (zs.flatMap Directory.flatten).length := by
      intro zs nonempty valid
      obtain ⟨z, zs', rfl⟩ := List.exists_cons_of_ne_nil nonempty
      have zPositive := FvapiProof.Store.History.directoryBlocksPositive z
        (valid z (List.mem_cons_self ..))
      have zLength := FvapiProof.Store.History.flattenLength z (valid z (List.mem_cons_self ..))
      simp only [List.flatMap_cons, List.length_append]
      omega
    have full : ∀ (z : Directory) (zs : List Directory), zs ≠ [] →
        PackedChildren (z :: zs) → z.blocks = blockCapacity z.level := by
      intro z zs nonempty packed
      apply packed z
      obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_ne_nil nonempty
      simp [List.dropLast_cons_cons]
    have headEqual : x.flatten = y.flatten := by
      by_cases xLast : xs = []
      · by_cases yLast : ys = []
        · subst xLast; subst yLast
          simpa using flat
        · exfalso
          have yFull := full y ys yLast yPacked
          have more := rest_pos ys yLast fun z member =>
            (yShape z (List.mem_cons_of_mem _ member)).1
          subst xLast
          have lengths := congrArg List.length flat
          simp only [List.flatMap_nil, List.append_nil, List.length_append] at lengths
          rw [sameLevel] at xCap
          omega
      · by_cases yLast : ys = []
        · exfalso
          have xFull := full x xs xLast xPacked
          have more := rest_pos xs xLast fun z member =>
            (xShape z (List.mem_cons_of_mem _ member)).1
          subst yLast
          have lengths := congrArg List.length flat
          simp only [List.flatMap_nil, List.append_nil, List.length_append] at lengths
          rw [← sameLevel] at yCap
          omega
        · have xFull := full x xs xLast xPacked
          have yFull := full y ys yLast yPacked
          have lengthEqual : x.flatten.length = y.flatten.length := by
            rw [xLength, yLength, xFull, yFull, sameLevel]
          exact List.append_inj_left flat lengthEqual
    have headSame := same x (List.mem_cons_self ..) y (List.mem_cons_self ..) xValid yValid
      xLevel yLevel headEqual
    subst headSame
    by_cases xLast : xs = []
    · by_cases yLast : ys = []
      · subst xLast; subst yLast; rfl
      · exfalso
        have more := rest_pos ys yLast fun z member =>
          (yShape z (List.mem_cons_of_mem _ member)).1
        subst xLast
        have lengths := congrArg List.length flat
        simp only [List.flatMap_nil, List.append_nil, List.length_append] at lengths
        omega
    · by_cases yLast : ys = []
      · exfalso
        have more := rest_pos xs xLast fun z member =>
          (xShape z (List.mem_cons_of_mem _ member)).1
        subst yLast
        have lengths := congrArg List.length flat
        simp only [List.flatMap_nil, List.append_nil, List.length_append] at lengths
        omega
      · have tails := List.append_cancel_left flat
        have rest := children_unique xs ys
          (fun a aIn b bIn => same a (List.mem_cons_of_mem _ aIn) b (List.mem_cons_of_mem _ bIn))
          xLast yLast
          (fun z member => xShape z (List.mem_cons_of_mem _ member))
          (fun z member => yShape z (List.mem_cons_of_mem _ member))
          (fun z member => xPacked z (by
            obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_ne_nil xLast
            simp only [List.dropLast_cons_cons] at member ⊢
            exact List.mem_cons_of_mem _ member))
          (fun z member => yPacked z (by
            obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_ne_nil yLast
            simp only [List.dropLast_cons_cons] at member ⊢
            exact List.mem_cons_of_mem _ member))
          tails
        rw [rest]

/-- Two canonical valid directories of one stream, level and flattened block list are equal. -/
theorem canonical_unique {caller : String} {first : Directory}
    (canonical : Canonical hash caller first) :
    ∀ {second : Directory}, Canonical hash caller second → first.Valid → second.Valid →
      first.stream = second.stream → first.level = second.level →
      first.flatten = second.flatten → first = second := by
  induction canonical with
  | leaf stream blocks =>
    intro second other _ valid sameStream sameLevel flat
    cases other with
    | leaf stream' blocks' =>
      simp only [Fvapi.Store.leaf, Directory.stream, Directory.flatten] at sameStream flat
      subst sameStream; subst flat; rfl
    | branch stream' level' children' _ =>
      exfalso
      have positive := branch_level_pos (by simpa only [Fvapi.Store.branch] using valid)
      simp only [Fvapi.Store.leaf, Fvapi.Store.branch, Directory.level] at sameLevel
      omega
  | branch stream level children childCanonical ih =>
    intro second other valid otherValid sameStream sameLevel flat
    cases other with
    | leaf stream' blocks' =>
      exfalso
      have positive := branch_level_pos (by simpa only [Fvapi.Store.branch] using valid)
      simp only [Fvapi.Store.leaf, Fvapi.Store.branch, Directory.level] at sameLevel
      omega
    | branch stream' level' children' otherCanonical =>
      simp only [Fvapi.Store.branch, Directory.stream, Directory.level, Directory.flatten]
        at sameStream sameLevel flat
      subst sameStream; subst sameLevel
      obtain ⟨nonempty, shape, packed⟩ :=
        branch_children (by simpa only [Fvapi.Store.branch] using valid)
      obtain ⟨otherNonempty, otherShape, otherPacked⟩ :=
        branch_children (by simpa only [Fvapi.Store.branch] using otherValid)
      have equal : children = children' :=
        children_unique (level := level) children children'
          (fun x xIn y yIn xValid yValid xLevel yLevel xyFlat =>
            ih x xIn (otherCanonical y yIn) xValid yValid
              ((shape x xIn).2.1.trans (otherShape y yIn).2.1.symm) (by omega) xyFlat)
          nonempty otherNonempty
          (fun x member => ⟨(shape x member).1, (shape x member).2.2⟩)
          (fun y member => ⟨(otherShape y member).1, (otherShape y member).2.2⟩)
          packed otherPacked flat
      subst equal; rfl

/-! The frozen fold builds canonical nodes only: `appendNode` keeps old nodes or calls the smart
constructors on old + new canonical children. -/

open FvapiProof.Store.N4Spine in
theorem appendNode_canonical {caller : String} :
    ∀ (fuel : Nat) (old : Directory) (block : Block) (next : Directory)
      (sibling : Option Directory),
      Canonical hash caller old → Fvapi.Store.appendNode caller hash fuel old block = .ok
        (next, sibling) →
        Canonical hash caller next ∧ ∀ added ∈ sibling, Canonical hash caller added
  | 0, _, _, _, _, _, ran => by
    simp [Fvapi.Store.appendNode] at ran
  | fuel + 1, .leaf ref stream summary blocks, block, next, sibling, canonical, ran => by
    simp only [Fvapi.Store.appendNode] at ran
    split at ran
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨.leaf _ _, by simp⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      refine ⟨canonical, fun added member => ?_⟩
      simp only [Option.mem_def, Option.some.injEq] at member
      subst member
      exact .leaf _ _
  | fuel + 1, .branch ref stream summary level blocks children, block, next, sibling, canonical,
      ran => by
    have kids : ∀ c ∈ children, Canonical hash caller c := by
      cases canonical with
      | branch _ _ _ kids => exact kids
    simp only [Fvapi.Store.appendNode] at ran
    obtain ⟨lastOld, lastAt, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨⟨last, added⟩, child, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    have lastIs : children.getLast? = some lastOld := by
      unfold Fvapi.Store.require at lastAt
      cases found : children.getLast? with
      | none => rw [found] at lastAt; cases lastAt
      | some x => rw [found] at lastAt; cases lastAt; rfl
    have lastMember : lastOld ∈ children := mem_of_getLast lastIs
    obtain ⟨lastCanonical, addedCanonical⟩ :=
      appendNode_canonical fuel lastOld block last added (kids lastOld lastMember) child
    cases added with
    | none =>
      dsimp only at ran
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      refine ⟨.branch _ _ _ fun c member => ?_, by simp⟩
      rcases List.mem_append.mp member with inner | single
      · exact kids c (mem_of_mem_dropLast' inner)
      · simp only [List.mem_singleton] at single
        subst single
        exact lastCanonical
    | some added =>
      have addedOk := addedCanonical added rfl
      dsimp only at ran
      split at ran
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        refine ⟨.branch _ _ _ fun c member => ?_, by simp⟩
        rcases List.mem_append.mp member with inner | pair
        · exact kids c (mem_of_mem_dropLast' inner)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at pair
          rcases pair with rfl | rfl
          · exact lastCanonical
          · exact addedOk
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        refine ⟨canonical, fun x member => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at member
        subst member
        exact .branch _ _ _ fun c inside => by
          simp only [List.mem_singleton] at inside
          subst inside
          exact addedOk

open FvapiProof.Store.N4Spine in
theorem appendBlock_canonical {caller : String} {head next : Head} {block : Block}
    (ran : Fvapi.Store.appendBlock caller hash head block = .ok next)
    (canonical : ∀ root ∈ head.root, Canonical hash caller root) :
    ∀ root ∈ next.root, Canonical hash caller root := by
  obtain ⟨root, rootAt, shape⟩ := appendBlock_shape ran
  intro other member
  rw [rootAt, Option.mem_def, Option.some.injEq] at member
  subst member
  rcases shape with ⟨-, rfl⟩ | ⟨old, first, sibling, oldAt, nodeAt, ⟨rfl, rfl⟩ |
    ⟨added, rfl, -, rfl⟩⟩
  · exact .leaf _ _
  · exact (appendNode_canonical 8 old block root none (canonical old (by simp [oldAt]))
      nodeAt).1
  · obtain ⟨firstOk, addedOk⟩ := appendNode_canonical 8 old block first (some added)
      (canonical old (by simp [oldAt])) nodeAt
    exact .branch _ _ _ fun c inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact firstOk
      · exact addedOk _ rfl

theorem appendDirectory_canonical {caller : String} :
    ∀ (blocks : List Block) (head next : Head), (∀ root ∈ head.root, Canonical hash caller root) →
      Fvapi.Store.appendDirectory caller hash head blocks = .ok next →
      ∀ root ∈ next.root, Canonical hash caller root
  | [], head, next, canonical, ran => by
    simp only [Fvapi.Store.appendDirectory, List.foldlM_nil, pure, Except.pure,
      Except.ok.injEq] at ran
    subst ran
    exact canonical
  | block :: rest, head, next, canonical, ran => by
    simp only [Fvapi.Store.appendDirectory, List.foldlM_cons] at ran
    cases step : Fvapi.Store.appendBlock caller hash head block with
    | error e => rw [step] at ran; cases ran
    | ok middle =>
      rw [step] at ran
      exact appendDirectory_canonical rest middle next (appendBlock_canonical step canonical) ran

/-! The bottom-up build: groups of 128 concatenate back, each nonempty, every non-last group
full. -/

section Groups
variable {α : Type}

theorem length_pos_of_nonempty {xs : List α} (nonempty : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact absurd rfl nonempty
  | cons => simp

theorem groups_flatten : ∀ (fuel : Nat) (xs : List α), xs.length ≤ fuel →
    (Fvapi.Store.nodeGroups fuel xs).flatten = xs
  | 0, [], _ => by simp [Fvapi.Store.nodeGroups]
  | 0, _ :: _, bound => by simp at bound
  | _ + 1, [], _ => by simp [Fvapi.Store.nodeGroups]
  | fuel + 1, x :: xs, bound => by
    simp only [Fvapi.Store.nodeGroups, List.flatten_cons]
    rw [groups_flatten fuel ((x :: xs).drop 128) (by simp at bound ⊢; omega)]
    exact List.take_append_drop _ _

theorem groups_member : ∀ (fuel : Nat) (xs : List α), ∀ g ∈ Fvapi.Store.nodeGroups fuel xs,
    g ≠ [] ∧ g.length ≤ 128
  | 0, _, _, member => by simp [Fvapi.Store.nodeGroups] at member
  | _ + 1, [], _, member => by simp [Fvapi.Store.nodeGroups] at member
  | fuel + 1, x :: xs, g, member => by
    simp only [Fvapi.Store.nodeGroups, List.mem_cons] at member
    rcases member with rfl | inner
    · exact ⟨by simp, List.length_take_le _ _⟩
    · exact groups_member fuel _ g inner

theorem groups_full : ∀ (fuel : Nat) (xs : List α), xs.length ≤ fuel →
    ∀ g ∈ (Fvapi.Store.nodeGroups fuel xs).dropLast, g.length = 128
  | 0, _, _, _, member => by simp [Fvapi.Store.nodeGroups] at member
  | _ + 1, [], _, _, member => by simp [Fvapi.Store.nodeGroups] at member
  | fuel + 1, x :: xs, bound, g, member => by
    simp only [Fvapi.Store.nodeGroups] at member
    cases rest : Fvapi.Store.nodeGroups fuel ((x :: xs).drop 128) with
    | nil => rw [rest] at member; simp at member
    | cons next others =>
      rw [rest, List.dropLast_cons_cons, List.mem_cons] at member
      rcases member with rfl | inner
      · -- a later group exists ⇒ more than 128 values remained after this one
        have flat := groups_flatten fuel ((x :: xs).drop 128) (by simp at bound ⊢; omega)
        rw [rest] at flat
        have nonempty := (groups_member fuel ((x :: xs).drop 128) next
          (by rw [rest]; exact List.mem_cons_self ..)).1
        have more : 0 < ((x :: xs).drop 128).length := by
          rw [← flat]
          simp only [List.flatten_cons, List.length_append]
          have := length_pos_of_nonempty nonempty
          omega
        simp only [List.length_drop] at more
        simp only [List.length_take]
        omega
      · exact groups_full fuel ((x :: xs).drop 128) (by simp at bound ⊢; omega) g
          (by rw [rest]; exact inner)

theorem groups_nonempty : ∀ (fuel : Nat) (xs : List α), xs ≠ [] → 0 < fuel →
    Fvapi.Store.nodeGroups fuel xs ≠ []
  | 0, _, _, positive => absurd positive (by decide)
  | _ + 1, [], empty, _ => absurd rfl empty
  | _ + 1, _ :: _, _, _ => by simp [Fvapi.Store.nodeGroups]

/-- One group exactly when the values fit one (≤ 128). -/
theorem groups_single (fuel : Nat) (xs : List α) (bound : xs.length ≤ fuel) (nonempty : xs ≠ [])
    (fits : xs.length ≤ 128) : Fvapi.Store.nodeGroups fuel xs = [xs] := by
  cases fuel with
  | zero => simp at bound; subst bound; exact absurd rfl nonempty
  | succ fuel =>
    cases xs with
    | nil => exact absurd rfl nonempty
    | cons x rest =>
      simp only [Fvapi.Store.nodeGroups, List.take_of_length_le fits, List.cons.injEq, true_and]
      rw [List.drop_of_length_le fits]
      cases fuel <;> simp [Fvapi.Store.nodeGroups]

end Groups

/-! The bottom-up levels: each level's nodes are canonical + valid, packed (every non-last node
full), their ranges consecutive; grouping by 128 preserves all of it one level up. -/

section Build
open FvapiProof.Store.History FvapiSpec.Store.Formats

theorem adjacent_of_consecutive : ∀ (c : Nat) (ranges : List Range), Consecutive c ranges →
    (∀ r ∈ ranges, r.Valid) → AdjacentRanges ranges
  | _, [], _, _ => trivial
  | _, [_], _, _ => trivial
  | c, a :: b :: rest, chain, valid => by
    obtain ⟨aFirst, bFirst, restChain⟩ := chain
    have aSpan := (valid a (by simp)).2.2.2.2.2
    refine ⟨by omega, adjacent_of_consecutive (c + a.count) (b :: rest) ⟨bFirst, restChain⟩
      (fun r member => valid r (List.mem_cons_of_mem _ member))⟩

theorem summary_first {c : Nat} {ranges : List Range} (chain : Consecutive c ranges)
    (nonempty : ranges ≠ []) : (Fvapi.Store.summary ranges).first = c + 1 := by
  cases ranges with
  | nil => exact absurd rfl nonempty
  | cons r rest =>
    simp only [Fvapi.Store.summary, List.head?_cons, Option.map_some, Option.getD_some]
    exact chain.1

theorem summary_count (ranges : List Range) :
    (Fvapi.Store.summary ranges).count = (ranges.map Range.count).sum := rfl

/-- A node list of one level: canonical, valid, of `stream` + level `h`, packed, its ranges
consecutive from `c`. -/
structure LevelOk (hash : Hash) (caller : String) (stream : Stream) (h c : Nat)
    (nodes : List Directory) :
    Prop where
  nonempty : nodes ≠ []
  node : ∀ x ∈ nodes, Canonical hash caller x ∧ x.Valid ∧ x.stream = stream ∧ x.level = h
  packed : PackedChildren nodes
  consecutive : Consecutive c (nodes.map Directory.range)

theorem sum_le_of_each {xs : List Directory} {bound : Nat}
    (each : ∀ x ∈ xs, x.blocks ≤ bound) :
    (xs.map Directory.blocks).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have head := each x (by simp)
    have tail := ih fun y member => each y (List.mem_cons_of_mem _ member)
    omega

theorem sum_full {xs : List Directory} {bound : Nat}
    (each : ∀ x ∈ xs, x.blocks = bound) :
    (xs.map Directory.blocks).sum = xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [each x (by simp), ih fun y member => each y (List.mem_cons_of_mem _ member)]
    omega

/-- Leaves over consecutive valid block groups: canonical, valid, ranges consecutive. -/
theorem leaves_ok (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) (stream : Stream)
    (streamValid : stream.Valid) : ∀ (c : Nat) (gs : List (List Block)),
    (∀ g ∈ gs, g ≠ [] ∧ g.length ≤ 128) →
    Consecutive c (gs.flatten.map Block.range) →
    (∀ b ∈ gs.flatten, b.stream = stream ∧ b.range.Valid ∧ b.ref.Valid ∧
      b.ref.kind = FvapiProof.Store.History.expectedBlockKind stream) →
    c + ((gs.flatten.map Block.range).map Range.count).sum ≤ maxNumber →
    (∀ x ∈ gs.map (Fvapi.Store.leaf caller hash stream),
      Canonical hash caller x ∧ x.Valid ∧ x.stream = stream ∧ x.level = 0) ∧
    Consecutive c ((gs.map (Fvapi.Store.leaf caller hash stream)).map Directory.range)
  | _, [], _, _, _, _ => ⟨by simp, trivial⟩
  | c, g :: rest, shapes, chain, facts, bound => by
    simp only [List.flatten_cons, List.map_append, consecutiveAppend] at chain
    obtain ⟨head, tail⟩ := chain
    simp only [List.flatten_cons, List.map_append, List.sum_append] at bound
    obtain ⟨nonempty, cap⟩ := shapes g (by simp)
    have gFacts : ∀ b ∈ g, b.stream = stream ∧ b.range.Valid ∧ b.ref.Valid ∧
        b.ref.kind = FvapiProof.Store.History.expectedBlockKind stream :=
      fun b member => facts b (by simp [member])
    have rangesNonempty : g.map Block.range ≠ [] := by simpa using nonempty
    have rangesValid : ∀ r ∈ g.map Block.range, r.Valid := by
      intro r member
      obtain ⟨b, inside, rfl⟩ := List.mem_map.mp member
      exact (gFacts b inside).2.1
    have exact := FvapiProof.Store.History.summaryRangesExact (g.map Block.range) rangesNonempty
      rangesValid (adjacent_of_consecutive c _ head rangesValid) (by omega)
    have valid := FvapiProof.Store.History.leafValid shape caller callerValid stream streamValid
      _ g (length_pos_of_nonempty nonempty) cap exact fun b member =>
        ⟨(gFacts b member).1, (gFacts b member).2.2.1, by
          have kind := (gFacts b member).2.2.2
          cases stream <;> exact kind⟩
    have restOk := leaves_ok shape caller callerValid stream streamValid
      (c + ((g.map Block.range).map Range.count).sum) rest
      (fun h member => shapes h (List.mem_cons_of_mem _ member)) tail
      (fun b member => facts b (by rw [List.flatten_cons]; exact List.mem_append_right _ member))
      (by omega)
    refine ⟨fun x member => ?_, ?_⟩
    · simp only [List.map_cons, List.mem_cons] at member
      rcases member with rfl | inner
      · exact ⟨.leaf _ _, valid, by simp [Fvapi.Store.leaf, Directory.stream],
          by simp [Fvapi.Store.leaf, Directory.level]⟩
      · exact restOk.1 x inner
    · simp only [List.map_cons]
      refine ⟨?_, ?_⟩
      · simp only [Fvapi.Store.leaf, Directory.range]
        exact summary_first head rangesNonempty
      · simp only [Fvapi.Store.leaf, Directory.range, summary_count]
        exact restOk.2

/-- Branches over groups of one level's nodes: canonical, valid, ranges consecutive. -/
theorem branches_ok (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) (stream : Stream)
    (streamValid : stream.Valid) (h : Nat) (high : h + 1 ≤ 7) :
    ∀ (c : Nat) (gs : List (List Directory)),
    (∀ g ∈ gs, g ≠ [] ∧ g.length ≤ 128) →
    (∀ x ∈ gs.flatten, Canonical hash caller x ∧ x.Valid ∧ x.stream = stream ∧ x.level = h) →
    PackedChildren gs.flatten →
    Consecutive c (gs.flatten.map Directory.range) →
    c + ((gs.flatten.map Directory.range).map Range.count).sum ≤ maxNumber →
    (gs.flatten.map Directory.blocks).sum ≤ maxNumber →
    (∀ x ∈ gs.map (Fvapi.Store.branch caller hash stream (h + 1)),
      Canonical hash caller x ∧ x.Valid ∧ x.stream = stream ∧ x.level = h + 1) ∧
    Consecutive c ((gs.map (Fvapi.Store.branch caller hash stream (h + 1))).map Directory.range)
  | _, [], _, _, _, _, _, _ => ⟨by simp, trivial⟩
  | c, g :: rest, shapes, nodes, packed, chain, bound, blocksBound => by
    simp only [List.flatten_cons, List.map_append, consecutiveAppend] at chain
    obtain ⟨head, tail⟩ := chain
    simp only [List.flatten_cons, List.map_append, List.sum_append] at bound blocksBound
    obtain ⟨nonempty, cap⟩ := shapes g (by simp)
    have gNodes : ∀ x ∈ g, Canonical hash caller x ∧ x.Valid ∧ x.stream = stream ∧ x.level = h :=
      fun x member => nodes x (by simp [member])
    have rangesNonempty : g.map Directory.range ≠ [] := by simpa using nonempty
    have rangesValid : ∀ r ∈ g.map Directory.range, r.Valid := by
      intro r member
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
      exact directoryRangeValid x (gNodes x inside).2.1
    have exact := FvapiProof.Store.History.summaryRangesExact (g.map Directory.range)
      rangesNonempty rangesValid (adjacent_of_consecutive c _ head rangesValid) (by omega)
    have gPacked : PackedChildren g := by
      intro x member
      apply packed x
      simp only [List.flatten_cons]
      cases rest.flatten with
      | nil => simpa using member
      | cons y ys =>
        rw [List.dropLast_append_cons]
        exact List.mem_append_left _ (FvapiProof.Store.N4Spine.mem_of_mem_dropLast' member)
    have gCapacity : (g.map Directory.blocks).sum ≤ blockCapacity (h + 1) := by
      have each : ∀ x ∈ g, x.blocks ≤ blockCapacity h := fun x member => by
        have := directoryCapacity x (gNodes x member).2.1
        rwa [(gNodes x member).2.2.2] at this
      have sum := sum_le_of_each each
      have stepUp : g.length * blockCapacity h ≤ blockCapacity (h + 1) := by
        simp only [blockCapacity, Nat.pow_succ]
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ cap
      omega
    have valid := FvapiProof.Store.History.branchValid shape caller callerValid stream streamValid
      _ (h + 1) g (by omega) high (length_pos_of_nonempty nonempty) cap
      (fun x member => (gNodes x member).2.1)
      (fun x member => ⟨(gNodes x member).2.2.1, by rw [(gNodes x member).2.2.2]⟩)
      exact gPacked gCapacity (by omega)
    have restPacked : PackedChildren rest.flatten := by
      intro x member
      apply packed x
      simp only [List.flatten_cons]
      cases restFlat : rest.flatten with
      | nil => rw [restFlat] at member; simp at member
      | cons y ys =>
        rw [restFlat] at member
        rw [List.dropLast_append_cons]
        exact List.mem_append_right _ member
    have restOk := branches_ok shape caller callerValid stream streamValid h high
      (c + ((g.map Directory.range).map Range.count).sum) rest
      (fun k member => shapes k (List.mem_cons_of_mem _ member))
      (fun x member => nodes x (by rw [List.flatten_cons]; exact List.mem_append_right _ member))
      restPacked tail (by omega) (by omega)
    refine ⟨fun x member => ?_, ?_⟩
    · simp only [List.map_cons, List.mem_cons] at member
      rcases member with rfl | inner
      · exact ⟨.branch _ _ _ fun y inside => (gNodes y inside).1, valid,
          by simp [Fvapi.Store.branch, Directory.stream],
          by simp [Fvapi.Store.branch, Directory.level]⟩
      · exact restOk.1 x inner
    · simp only [List.map_cons]
      refine ⟨?_, ?_⟩
      · simp only [Fvapi.Store.branch, Directory.range]
        exact summary_first head rangesNonempty
      · simp only [Fvapi.Store.branch, Directory.range, summary_count]
        exact restOk.2

/-- Members of the non-last groups are non-last values (the last group is nonempty). -/
theorem mem_dropLast_of_group {α : Type} : ∀ (gs : List (List α)), (∀ g ∈ gs, g ≠ []) →
    ∀ g ∈ gs.dropLast, ∀ x ∈ g, x ∈ gs.flatten.dropLast
  | [], _, _, member, _, _ => by simp at member
  | [_], _, _, member, _, _ => by simp at member
  | g :: h :: rest, nonempty, k, member, x, inside => by
    rw [List.dropLast_cons_cons, List.mem_cons] at member
    simp only [List.flatten_cons]
    have hNonempty := nonempty h (by simp)
    have tailNonempty : (h :: rest).flatten ≠ [] := by
      simp only [List.flatten_cons]
      intro empty
      exact hNonempty (List.append_eq_nil_iff.mp empty).1
    obtain ⟨y, ys, tailIs⟩ := List.exists_cons_of_ne_nil tailNonempty
    simp only [List.flatten_cons] at tailIs
    rw [tailIs, List.dropLast_append_cons]
    rcases member with rfl | inner
    · exact List.mem_append_left _ inside
    · have deeper := mem_dropLast_of_group (h :: rest)
        (fun j member => nonempty j (List.mem_cons_of_mem _ member)) k inner x inside
      simp only [List.flatten_cons] at deeper
      rw [tailIs] at deeper
      exact List.mem_append_right _ deeper

theorem leaves_packed (caller : String) (stream : Stream) (blocks : List Block) :
    PackedChildren ((Fvapi.Store.nodeGroups blocks.length blocks).map
      (Fvapi.Store.leaf caller hash stream)) := by
  intro x member
  rw [← List.map_dropLast] at member
  obtain ⟨g, inside, rfl⟩ := List.mem_map.mp member
  have full := groups_full blocks.length blocks (Nat.le_refl _) g inside
  simp [Fvapi.Store.leaf, Directory.blocks, Directory.level, blockCapacity, full]

theorem branches_packed (caller : String) (stream : Stream) (h : Nat) (nodes : List Directory)
    (shape : ∀ x ∈ nodes, x.level = h) (packed : PackedChildren nodes) :
    PackedChildren ((Fvapi.Store.nodeGroups nodes.length nodes).map
      (Fvapi.Store.branch caller hash stream (h + 1))) := by
  intro x member
  rw [← List.map_dropLast] at member
  obtain ⟨g, inside, rfl⟩ := List.mem_map.mp member
  have full := groups_full nodes.length nodes (Nat.le_refl _) g inside
  have flat := groups_flatten nodes.length nodes (Nat.le_refl _)
  have each : ∀ y ∈ g, y.blocks = blockCapacity h := by
    intro y yIn
    have nonLast := mem_dropLast_of_group (Fvapi.Store.nodeGroups nodes.length nodes)
      (fun k member => (groups_member nodes.length nodes k member).1) g inside y yIn
    rw [flat] at nonLast
    have := packed y nonLast
    have levelIs := shape y (by rw [← flat]; exact List.mem_flatten.mpr ⟨g,
      FvapiProof.Store.N4Spine.mem_of_mem_dropLast' inside, yIn⟩)
    rwa [levelIs] at this
  have sum := sum_full each
  simp only [Fvapi.Store.branch, Directory.blocks, Directory.level, sum, full, blockCapacity,
    Nat.pow_succ]
  rw [Nat.mul_comm]

theorem fit_facts {stream : Stream} : ∀ (c : Nat) (blocks : List Block),
    AddedBlocksFit stream c blocks →
    Consecutive c (blocks.map Block.range) ∧ ∀ b ∈ blocks, b.stream = stream ∧ b.range.Valid ∧
      b.ref.Valid ∧ b.ref.kind = FvapiProof.Store.History.expectedBlockKind stream
  | _, [], _ => ⟨trivial, by simp⟩
  | c, b :: rest, ⟨sameStream, first, rangeValid, refValid, kind, tailFit⟩ => by
    obtain ⟨chain, facts⟩ := fit_facts (c + b.range.count) rest tailFit
    refine ⟨⟨first, chain⟩, fun x member => ?_⟩
    rcases List.mem_cons.mp member with rfl | inner
    · exact ⟨sameStream, rangeValid, refValid, kind⟩
    · exact facts x inner

theorem range_counts {nodes : List Directory} (valid : ∀ x ∈ nodes, x.Valid) :
    ((nodes.map Directory.range).map Range.count).sum =
      (((nodes.flatMap Directory.flatten).map Block.range).map Range.count).sum := by
  induction nodes with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    rw [FvapiProof.Store.History.flattenCount x (valid x (by simp)),
      ih fun y member => valid y (List.mem_cons_of_mem _ member)]

theorem block_counts {nodes : List Directory} (valid : ∀ x ∈ nodes, x.Valid) :
    (nodes.map Directory.blocks).sum = (nodes.flatMap Directory.flatten).length := by
  induction nodes with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    rw [FvapiProof.Store.History.flattenLength x (valid x (by simp)),
      ih fun y member => valid y (List.mem_cons_of_mem _ member)]

theorem high_level {h n : Nat} (more : 128 ^ (h + 1) < n) (bounded : n ≤ maxNumber) :
    h + 1 ≤ 7 := by
  apply Classical.byContradiction
  intro deep
  have six : 128 ^ 8 ≤ 128 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have big : maxNumber < 128 ^ 8 := by decide
  omega

theorem leaves_flatten (caller : String) (stream : Stream) : ∀ (gs : List (List Block)),
    (gs.map (Fvapi.Store.leaf caller hash stream)).flatMap Directory.flatten = gs.flatten
  | [] => rfl
  | g :: rest => by
    simp only [List.map_cons, List.flatMap_cons, List.flatten_cons,
      leaves_flatten caller stream rest, Fvapi.Store.leaf, Directory.flatten]

theorem branches_flatten (caller : String) (stream : Stream) (level : Nat) :
    ∀ (gs : List (List Directory)),
    (gs.map (Fvapi.Store.branch caller hash stream level)).flatMap Directory.flatten =
      gs.flatten.flatMap Directory.flatten
  | [] => rfl
  | g :: rest => by
    simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, List.flatMap_append,
      branches_flatten caller stream level rest, Fvapi.Store.branch, Directory.flatten]

/-- Each level up groups ≥ 2 nodes, until one root remains (8 levels cover `maxNumber`). -/
theorem buildLevels_ok (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) (stream : Stream)
    (streamValid : stream.Valid) (blocks : List Block) (total : blocks.length ≤ maxNumber)
    (counts : ((blocks.map Block.range).map Range.count).sum ≤ maxNumber) :
    ∀ (fuel h : Nat) (nodes : List Directory), fuel + h = 8 →
      LevelOk hash caller stream h 0 nodes → nodes.flatMap Directory.flatten = blocks →
      (0 < h → 128 ^ h < blocks.length) →
      (0 < h → nodes.length = 1 → ∀ x ∈ nodes, ∃ ref range total children,
        x = Directory.branch ref stream range h total children ∧ 2 ≤ children.length) →
      ∃ root, Fvapi.Store.buildLevels caller hash stream fuel h nodes = some root ∧
        Canonical hash caller root ∧ root.RootValid ∧ root.stream = stream ∧ root.flatten = blocks
  | fuel, h, [], _, level, _, _, _ => absurd rfl level.nonempty
  | fuel, h, [x], _, level, flat, minimal, wide => by
    obtain ⟨canonical, valid, streamAt, levelAt⟩ := level.node x (by simp)
    have built : Fvapi.Store.buildLevels caller hash stream fuel h [x] = some x := by
      cases fuel <;> simp [Fvapi.Store.buildLevels]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at flat
    have blocksAt := FvapiProof.Store.History.flattenLength x valid
    rw [flat] at blocksAt
    refine ⟨x, built, canonical, ⟨valid, ?_, by omega, ?_, ?_⟩, streamAt, flat⟩
    · exact level.consecutive.1
    · rcases Nat.eq_zero_or_pos h with zero | positive
      · exact .inl (levelAt.trans zero)
      · exact .inr (by rw [levelAt]; omega)
    · cases x with
      | leaf => trivial
      | branch ref stream' range level' total children =>
        have positive := branch_level_pos valid
        simp only [Directory.level] at levelAt
        obtain ⟨_, _, _, kids, same, wideEnough⟩ := wide (by omega) rfl
          (Directory.branch ref stream' range level' total children) (List.mem_singleton_self _)
        have kidsAt := (Directory.branch.inj same).2.2.2.2.2
        rw [kidsAt]
        exact wideEnough
  | fuel, h, x :: y :: rest, sum, level, flat, _, _ => by
    have nodes := x :: y :: rest
    have xFacts := level.node x (by simp)
    have yFacts := level.node y (by simp)
    have xFull := level.packed x (by simp)
    rw [xFacts.2.2.2] at xFull
    have yPositive := FvapiProof.Store.History.directoryBlocksPositive y yFacts.2.1
    have lengthIs := block_counts fun z member => (level.node z member).2.1
    rw [flat] at lengthIs
    simp only [List.map_cons, List.sum_cons] at lengthIs
    have more : 128 ^ (h + 1) < blocks.length := by
      simp only [blockCapacity] at xFull
      omega
    have high := high_level more total
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have groupsFlat := groups_flatten (x :: y :: rest).length (x :: y :: rest) (Nat.le_refl _)
    have nodeFacts : ∀ z ∈ (Fvapi.Store.nodeGroups (x :: y :: rest).length
        (x :: y :: rest)).flatten, Canonical hash caller z ∧ z.Valid ∧ z.stream = stream ∧
        z.level = h := by
      rw [groupsFlat]; exact level.node
    have validNodes : ∀ z ∈ x :: y :: rest, z.Valid := fun z member => (level.node z member).2.1
    have built := branches_ok shape caller callerValid stream streamValid h high 0
      (Fvapi.Store.nodeGroups (x :: y :: rest).length (x :: y :: rest))
      (fun g member => groups_member _ _ g member) nodeFacts
      (by rw [groupsFlat]; exact level.packed) (by rw [groupsFlat]; exact level.consecutive)
      (by rw [groupsFlat, range_counts validNodes, flat]; omega)
      (by rw [groupsFlat, block_counts validNodes, flat]; exact total)
    have nextLevel : LevelOk hash caller stream (h + 1) 0
        ((Fvapi.Store.nodeGroups (x :: y :: rest).length (x :: y :: rest)).map
          (Fvapi.Store.branch caller hash stream (h + 1))) :=
      ⟨by simpa using groups_nonempty _ (x :: y :: rest) (by simp) (by simp), built.1,
        branches_packed caller stream h (x :: y :: rest) (fun z member =>
          (level.node z member).2.2.2) level.packed, built.2⟩
    have nextFlat : ((Fvapi.Store.nodeGroups (x :: y :: rest).length (x :: y :: rest)).map
        (Fvapi.Store.branch caller hash stream (h + 1))).flatMap Directory.flatten = blocks := by
      rw [branches_flatten, groupsFlat, flat]
    have nextWide : 0 < h + 1 → ((Fvapi.Store.nodeGroups (x :: y :: rest).length
        (x :: y :: rest)).map (Fvapi.Store.branch caller hash stream (h + 1))).length = 1 →
        ∀ z ∈ (Fvapi.Store.nodeGroups (x :: y :: rest).length (x :: y :: rest)).map
          (Fvapi.Store.branch caller hash stream (h + 1)), ∃ ref range total children,
          z = Directory.branch ref stream range (h + 1) total children ∧
            2 ≤ children.length := by
      intro _ single z member
      rw [List.length_map] at single
      obtain ⟨g, groupsAt⟩ : ∃ g, Fvapi.Store.nodeGroups (x :: y :: rest).length
          (x :: y :: rest) = [g] := List.length_eq_one_iff.mp single
      rw [groupsAt] at groupsFlat member
      have gIs : g = x :: y :: rest := by simpa using groupsFlat
      subst gIs
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at member
      subst member
      exact ⟨_, _, _, _, rfl, by simp⟩
    rw [show Fvapi.Store.buildLevels caller hash stream (fuel' + 1) h (x :: y :: rest) =
        Fvapi.Store.buildLevels caller hash stream fuel' (h + 1)
          ((Fvapi.Store.nodeGroups (x :: y :: rest).length (x :: y :: rest)).map
            (Fvapi.Store.branch caller hash stream (h + 1))) by
      simp [Fvapi.Store.buildLevels]]
    exact buildLevels_ok shape caller callerValid stream streamValid blocks total counts fuel'
      (h + 1) _ (by omega) nextLevel nextFlat (fun _ => more) nextWide

end Build

/-! The guards: `guardBlocks` = `appendBlock`'s per-block checks over the running counts. -/

section Guards
open FvapiProof.Store.History

theorem blockFits_iff {stream : Stream} {count total : Nat} {b : Block} :
    Fvapi.Store.blockFits stream count total b ↔ b.stream = stream ∧ b.range.first = count + 1 ∧
      b.range.Valid ∧ b.ref.Valid ∧
      b.ref.kind = FvapiProof.Store.History.expectedBlockKind stream ∧
      total + 1 ≤ maxNumber ∧ count + b.range.count ≤ maxNumber := by
  unfold Fvapi.Store.blockFits
  cases stream <;> exact Iff.rfl

theorem guardBlocks_ok {stream : Stream} : ∀ (count total : Nat) (blocks : List Block),
    AddedBlocksFit stream count blocks → total + blocks.length ≤ maxNumber →
    count + ((blocks.map Block.range).map Range.count).sum ≤ maxNumber →
    Fvapi.Store.guardBlocks stream count total blocks =
      .ok (count + ((blocks.map Block.range).map Range.count).sum, total + blocks.length)
  | count, total, [], _, _, _ => by simp [Fvapi.Store.guardBlocks]
  | count, total, b :: rest, ⟨sameStream, first, rangeValid, refValid, kind, tailFit⟩,
      totalBound, countBound => by
    simp only [List.length_cons, List.map_cons, List.sum_cons] at totalBound countBound
    have fits : Fvapi.Store.blockFits stream count total b :=
      blockFits_iff.mpr ⟨sameStream, first, rangeValid, refValid, kind, by omega, by omega⟩
    simp only [Fvapi.Store.guardBlocks, fits, ↓reduceIte]
    rw [guardBlocks_ok (count + b.range.count) (total + 1) rest tailFit (by omega) (by omega)]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Except.ok.injEq, Prod.mk.injEq]
    omega

theorem guardBlocks_error {stream : Stream} : ∀ (count total : Nat) (blocks : List Block),
    total ≤ maxNumber → count ≤ maxNumber →
    ¬ (AddedBlocksFit stream count blocks ∧ total + blocks.length ≤ maxNumber ∧
      count + ((blocks.map Block.range).map Range.count).sum ≤ maxNumber) →
    Fvapi.Store.guardBlocks stream count total blocks = .error .invalid
  | count, total, [], totalOk, countOk, bad => by
    exfalso
    exact bad ⟨trivial, by simpa using totalOk, by simpa using countOk⟩
  | count, total, b :: rest, _, _, bad => by
    by_cases fits : Fvapi.Store.blockFits stream count total b
    · simp only [Fvapi.Store.guardBlocks, fits, ↓reduceIte]
      obtain ⟨sameStream, first, rangeValid, refValid, kind, totalNext, countNext⟩ :=
        blockFits_iff.mp fits
      apply guardBlocks_error (count + b.range.count) (total + 1) rest (by omega) (by omega)
      rintro ⟨fit, totalBound, countBound⟩
      apply bad
      refine ⟨⟨sameStream, first, rangeValid, refValid, kind, fit⟩, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.map_cons, List.sum_cons]
        omega
    · simp only [Fvapi.Store.guardBlocks, fits, ↓reduceIte]

end Guards

theorem level_unique {n first second : Nat}
    (firstLow : first = 0 ∨ 128 ^ first < n) (firstHigh : n ≤ 128 ^ (first + 1))
    (secondLow : second = 0 ∨ 128 ^ second < n) (secondHigh : n ≤ 128 ^ (second + 1)) :
    first = second := by
  rcases Nat.lt_trichotomy first second with less | same | more
  · exfalso
    rcases secondLow with zero | low
    · omega
    · have step : 128 ^ (first + 1) ≤ 128 ^ second := Nat.pow_le_pow_right (by decide) less
      omega
  · exact same
  · exfalso
    rcases firstLow with zero | low
    · omega
    · have step : 128 ^ (second + 1) ≤ 128 ^ first := Nat.pow_le_pow_right (by decide) more
      omega

theorem root_bounds {d : Directory} (valid : d.RootValid) :
    (d.level = 0 ∨ 128 ^ d.level < d.blocks) ∧ d.blocks ≤ 128 ^ (d.level + 1) :=
  ⟨valid.2.2.2.1, FvapiProof.Store.History.directoryCapacity d valid.1⟩

open FvapiProof.Store.History FvapiSpec.Store.Formats in
/-- SW-K2 K3: the bottom-up build = the frozen append fold from the empty head, ok and error
alike (E-A28 SHA-256 output shape + a token-valid caller + a valid stream: the fold's own
validity premises). -/
theorem buildDirectory_eq (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) (stream : Stream)
    (streamValid : stream.Valid) (blocks : List Block) :
    Fvapi.Store.buildDirectory caller hash stream blocks =
      Fvapi.Store.appendDirectory caller hash ⟨stream, 0, 0, none⟩ blocks := by
  have emptyValid : (⟨stream, 0, 0, none⟩ : Head).Valid := ⟨streamValid, .inl ⟨rfl, rfl, rfl⟩⟩
  by_cases good : AddedBlocksFit stream 0 blocks ∧ 0 + blocks.length ≤ maxNumber ∧
      0 + ((blocks.map Block.range).map Range.count).sum ≤ maxNumber
  · obtain ⟨fit, totalBound, countBound⟩ := good
    obtain ⟨next, folded, relation, nextCount, nextBlocks⟩ :=
      FvapiProof.Store.History.appendDirectoryFits shape caller callerValid ⟨stream, 0, 0, none⟩
        blocks emptyValid fit totalBound countBound
    rw [folded]
    unfold Fvapi.Store.buildDirectory
    rw [guardBlocks_ok 0 0 blocks fit totalBound countBound]
    simp only [bind, Except.bind]
    cases blocks with
    | nil =>
      have nextIs : next = ⟨stream, 0, 0, none⟩ := by
        simpa [Fvapi.Store.appendDirectory, pure, Except.pure] using folded.symm
      subst nextIs
      simp [Fvapi.Store.nodeGroups, Fvapi.Store.buildLevels, pure, Except.pure]
    | cons b rest =>
      obtain ⟨chain, facts⟩ := fit_facts 0 _ fit
      have groupsFlat := groups_flatten (b :: rest).length (b :: rest) (Nat.le_refl _)
      have leavesOk := leaves_ok shape caller callerValid stream streamValid 0
        (Fvapi.Store.nodeGroups (b :: rest).length (b :: rest)) (fun g member =>
          groups_member _ _ g member) (by rw [groupsFlat]; exact chain)
        (by rw [groupsFlat]; exact facts) (by rw [groupsFlat]; omega)
      have level0 : LevelOk hash caller stream 0 0 ((Fvapi.Store.nodeGroups (b :: rest).length
          (b :: rest)).map (Fvapi.Store.leaf caller hash stream)) :=
        ⟨by simpa using groups_nonempty _ (b :: rest) (by simp) (by simp), leavesOk.1,
          leaves_packed caller stream (b :: rest), leavesOk.2⟩
      have flat0 : ((Fvapi.Store.nodeGroups (b :: rest).length (b :: rest)).map
          (Fvapi.Store.leaf caller hash stream)).flatMap Directory.flatten = b :: rest := by
        rw [leaves_flatten, groupsFlat]
      obtain ⟨root, built, canonical, rootValid, rootStream, rootFlat⟩ :=
        buildLevels_ok shape caller callerValid stream streamValid (b :: rest) (by omega)
          (by omega) 8 0 _ rfl level0 flat0 (fun zero => absurd zero (by decide))
          (fun zero => absurd zero (by decide))
      rw [built]
      have levelBound := FvapiProof.Store.History.directoryLevelBound root rootValid.1
      simp only [show ¬ (7 < root.level) by omega, ↓reduceIte, pure, Except.pure]
      obtain ⟨-, nextValid, sameStream, flatEq, -, -⟩ := relation
      rcases nextValid.2 with ⟨-, countZero, -⟩ |
        ⟨d, rootIs, dRootValid, dStream, countIs, blocksIs⟩
      · exfalso
        have positive := (facts b (by simp)).2.1.2.2.2.1
        simp only [List.map_cons, List.sum_cons] at nextCount
        omega
      · have dCanonical := appendDirectory_canonical (b :: rest) ⟨stream, 0, 0, none⟩ next
          (by simp) folded d (by simp [rootIs])
        have dFlat : d.flatten = b :: rest := by
          simpa [rootIs] using flatEq.symm
        have rootBlocks := FvapiProof.Store.History.flattenLength root rootValid.1
        have dBlocks := FvapiProof.Store.History.flattenLength d dRootValid.1
        rw [rootFlat] at rootBlocks
        rw [dFlat] at dBlocks
        have sameLevel : root.level = d.level :=
          level_unique (n := (b :: rest).length)
            (by rw [rootBlocks]; exact (root_bounds rootValid).1)
            (by rw [rootBlocks]; exact (root_bounds rootValid).2)
            (by rw [dBlocks]; exact (root_bounds dRootValid).1)
            (by rw [dBlocks]; exact (root_bounds dRootValid).2)
        have equal := canonical_unique canonical dCanonical rootValid.1 dRootValid.1
          (rootStream.trans (dStream.trans sameStream.symm).symm) sameLevel
          (rootFlat.trans dFlat.symm)
        subst equal
        rcases next with ⟨nextStream, count, total, nextRoot⟩
        simp only at rootIs sameStream nextCount nextBlocks
        subst rootIs
        simp only [Except.ok.injEq, Head.mk.injEq]
        exact ⟨sameStream, nextCount.symm, nextBlocks.symm, trivial⟩
  · have refused := guardBlocks_error 0 0 blocks (by decide) (by decide) good
    unfold Fvapi.Store.buildDirectory
    rw [refused, FvapiProof.Store.History.appendDirectoryRefuses shape caller callerValid blocks
      ⟨stream, 0, 0, none⟩ emptyValid fun next relation => good
        (FvapiProof.Store.History.fitOfRelation _ next blocks relation)]
    rfl

#print axioms buildDirectory_eq

#print axioms canonical_unique
#print axioms appendDirectory_canonical

end FvapiProof.Store.K2Directory
