import FvapiSpec.StoreCoherence

namespace FvapiProof.Store

open FvapiSpec.Store

theorem rejectionIdentity : FvapiSpec.StoreCoherence.RejectionIdentity := by
  intro policy state command facts next error applied
  cases applied with
  | rejected _ => rfl

theorem checkpointTailExact : FvapiSpec.StoreCoherence.CheckpointTailExact := by
  intro encodeEvent state checkpoint countLimit byteLimit exact
  rcases exact with ⟨_, source, tail, _, _, _, countBound, byteBound⟩
  refine ⟨?_, countBound, byteBound⟩
  rw [source, tail]
  exact List.take_append_drop _ _

theorem pageProgress : FvapiSpec.StoreCoherence.PageProgress := by
  intro collection position limit budget encodedSize page exact
  rcases exact with ⟨_, _, _, positionBound, _, shape, _, _, next, _, progress⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [shape]
    exact List.take_prefix _ _
  · intro remaining
    have nonempty : collection.drop position ≠ [] := by
      intro empty
      have lengths := congrArg List.length empty
      simp only [List.length_drop, List.length_nil] at lengths
      omega
    have positive := (progress nonempty).1
    intro empty
    simp only [empty, List.length_nil] at positive
    omega
  · have lengthDrop : (collection.drop position).length = collection.length - position :=
      List.length_drop
    rw [next]
    split
    · simp only [Option.isSome_some, true_iff]
      omega
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      omega

theorem counterModelExact : FvapiSpec.StoreCoherence.CounterModelExact := by
  constructor
  · intro old amount
    by_cases oldBound : old ≤ maxNumber
    · by_cases sumBound : old + amount ≤ maxNumber
      · refine ⟨.ok (old + amount), CounterOutcome.ok oldBound sumBound, ?_⟩
        intro other relation
        cases relation <;> simp_all <;> omega
      · refine ⟨.error (.overflow "counter"), CounterOutcome.exhausted oldBound (by omega), ?_⟩
        intro other relation
        cases relation <;> simp_all <;> omega
    · refine ⟨.error .invalid, CounterOutcome.invalid (by omega), ?_⟩
      intro other relation
      cases relation <;> simp_all <;> omega
  · constructor
    · apply CounterOutcome.ok <;> simp [maxNumber]
    · apply CounterOutcome.exhausted <;> simp [maxNumber]

theorem allocationConsumes {used : List String} {budget : Nat} {input remaining : List Entropy}
    {result : Except AllocationError String}
    (allocation : Allocate used budget input result remaining) :
    ∃ consumed, input = consumed ++ remaining ∧ consumed.length ≤ budget ∧
      (∀ id, result = .ok id → Hex 32 id ∧ id ∉ used) := by
  induction allocation with
  | empty positive =>
    refine ⟨[], rfl, by simp, ?_⟩
    intro id impossible
    cases impossible
  | unavailable positive =>
    refine ⟨[.unavailable], rfl, ?_, ?_⟩
    · simp only [List.length_singleton]
      omega
    · intro id impossible
      cases impossible
  | fresh positive grammar unused =>
    refine ⟨[.candidate _], rfl, ?_, ?_⟩
    · simp only [List.length_singleton]
      omega
    · intro id equal
      cases equal
      exact ⟨grammar, unused⟩
  | exhausted grammar used =>
    refine ⟨[.candidate _], rfl, by simp, ?_⟩
    intro id impossible
    cases impossible
  | @collision budget candidate restInput restRemaining result positive grammar used rest ih =>
    rcases ih with ⟨consumed, suffix, bound, fresh⟩
    refine ⟨.candidate candidate :: consumed, ?_, ?_, fresh⟩
    · simp only [List.cons_append]
      rw [suffix]
    · simp only [List.length_cons]
      omega

theorem allocationBounded : FvapiSpec.StoreCoherence.AllocationBounded := by
  intro used input result remaining relation
  exact allocationConsumes relation

theorem recoveryOracleNonvacuous : FvapiSpec.StoreCoherence.RecoveryOracleNonvacuous := by
  intro hash limits acknowledgments persistence error initialized existsImage healthy
  rcases existsImage with ⟨image, choice⟩
  rcases healthy initialized image choice with ⟨state, accepted, _⟩
  cases accepted

theorem seekProperties {directory : Directory} {position : Nat}
    {path : List (RecordRef .historyNode)} {block : Block}
    (seek : Seek position directory path block) : directory.Valid →
    block ∈ directory.flatten ∧ block.range.first ≤ position ∧ position ≤ block.range.last ∧
      path.length = directory.level + 1 := by
  induction seek with
  | leaf member lower upper =>
    intro _
    exact ⟨by simpa only [Directory.flatten] using member, lower, upper, rfl⟩
  | @branch ref stream summary level blocks children child path block member lower upper seek ih =>
    intro valid
    cases valid with
    | branch _ _ _ _ _ childrenValid levels _ _ _ _ =>
      rcases ih (childrenValid child member) with ⟨contained, blockLower, blockUpper, length⟩
      refine ⟨?_, blockLower, blockUpper, ?_⟩
      · simpa only [Directory.flatten] using
          (List.mem_flatMap.mpr ⟨child, member, contained⟩)
      · simp only [List.length_cons, Directory.level]
        have height := (levels child member).2
        omega

theorem directorySeekExact : FvapiSpec.StoreCoherence.DirectorySeekExact := by
  intro directory position path block valid seek
  exact seekProperties seek valid.1

theorem uniqueHandle (table : List Cursor) (unique : (table.map Cursor.handle).Nodup)
    (first second : Cursor) (firstMember : first ∈ table) (secondMember : second ∈ table)
    (equal : first.handle = second.handle) : first = second := by
  induction table with
  | nil => simp at firstMember
  | cons head rest ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp firstMember with headFirst | firstTail
    · subst first
      rcases List.mem_cons.mp secondMember with headSecond | secondTail
      · exact headSecond.symm
      · exact False.elim (unique.1 (equal ▸ List.mem_map.mpr ⟨second, secondTail, rfl⟩))
    · rcases List.mem_cons.mp secondMember with headSecond | secondTail
      · subst second
        exact False.elim (unique.1 (equal ▸ List.mem_map.mpr ⟨first, firstTail, rfl⟩))
      · exact ih unique.2 firstTail secondTail

theorem snapshotModelExact : FvapiSpec.StoreCoherence.SnapshotModelExact := by
  classical
  intro table now handle context valid
  by_cases found : ∃ cursor ∈ table, cursor.handle = handle ∧
      ContextEqual cursor.context context ∧ now < cursor.expires
  · rcases found with ⟨cursor, member, handleEqual, contextEqual, live⟩
    refine ⟨.valid cursor.position, CursorDecision.valid member handleEqual contextEqual live, ?_⟩
    intro other relation
    cases relation with
    | valid otherMember otherHandle otherContext otherLive =>
      congr 1
      exact congrArg Cursor.position
        (uniqueHandle table valid.1 cursor _ member otherMember
          (handleEqual.trans otherHandle.symm))
    | invalid refused =>
      rcases refused cursor member with badHandle | badContext | expired
      · exact False.elim (badHandle handleEqual)
      · exact False.elim (badContext contextEqual)
      · omega
  · have refused : ∀ cursor ∈ table, cursor.handle ≠ handle ∨
        ¬ ContextEqual cursor.context context ∨ cursor.expires ≤ now := by
      intro cursor member
      by_cases handleEqual : cursor.handle = handle
      · by_cases contextEqual : ContextEqual cursor.context context
        · right; right
          apply Nat.le_of_not_gt
          intro live
          exact found ⟨cursor, member, handleEqual, contextEqual, live⟩
        · exact Or.inr (Or.inl contextEqual)
      · exact Or.inl handleEqual
    refine ⟨.invalid, CursorDecision.invalid refused, ?_⟩
    intro other relation
    cases relation with
    | invalid _ => rfl
    | valid member handleEqual contextEqual live =>
      exact False.elim (found ⟨_, member, handleEqual, contextEqual, live⟩)

end FvapiProof.Store
