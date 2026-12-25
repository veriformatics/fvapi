import FvapiSpec.StoreCoherence
import Init.Data.List.Sort.Lemmas
import Init.Data.String.Lemmas.StringOrder

namespace FvapiProof.Store.Model

open FvapiSpec.Store

private def support (state : State) : IndexKind → List IndexItem
  | .entries => state.entries.map (fun entry => .entry entry.identity)
  | .entryHeads => state.entries.map (fun entry => .entryHead entry.identity)
  | .spec => state.entries.flatMap fun entry =>
      (arrayAt entry.payload "targets").map fun target =>
        .spec (textAt target "spec_id") entry.identity
  | .digest => state.entries.flatMap fun entry =>
      (arrayAt entry.payload "targets").map fun target =>
        .digest (textAt target "statement_digest") entry.identity
  | .subject => state.entries.filterMap fun entry =>
      ((member (field entry.payload "subject") "artifact_sha256").bind Fvapi.Json.Value.asStr?).map
        (fun hash => .subject hash entry.identity)
  | .rows => state.revisions.map fun row => .row row.caller row.id row.revision
  | .openMiss => state.revisions.map fun row =>
      .openMiss row.caller row.origin.keys row.id row.revision
  | .idempotency => state.origins.flatMap fun origin => origin.idempotency.toList.map fun key =>
      .idempotency origin.caller key origin.id

theorem finiteIndexSupport {state : State} {kind : IndexKind} {item : IndexItem}
    (denotes : IndexDenotes state kind item) : item ∈ support state kind := by
  cases kind <;> cases item <;> simp only [IndexDenotes] at denotes
  all_goals try contradiction
  case entries.entry =>
    rcases denotes with ⟨entry, member, equal⟩
    exact List.mem_map.mpr ⟨entry, member, congrArg IndexItem.entry equal⟩
  case entryHeads.entryHead =>
    rcases denotes with ⟨entry, member, equal, _⟩
    exact List.mem_map.mpr ⟨entry, member, congrArg IndexItem.entryHead equal⟩
  case spec.spec =>
    rcases denotes with ⟨entry, member, equal, target, targetMember, key⟩
    exact List.mem_flatMap.mpr ⟨entry, member,
      List.mem_map.mpr ⟨target, targetMember, by simp [equal, key]⟩⟩
  case digest.digest =>
    rcases denotes with ⟨entry, member, equal, target, targetMember, key⟩
    exact List.mem_flatMap.mpr ⟨entry, member,
      List.mem_map.mpr ⟨target, targetMember, by simp [equal, key]⟩⟩
  case subject.subject =>
    rcases denotes with ⟨entry, member, equal, hash⟩
    exact List.mem_filterMap.mpr ⟨entry, member, by simp [hash, equal, Fvapi.Json.Value.asStr?]⟩
  case rows.row caller id revision =>
    rcases denotes with ⟨row, selected, equal⟩
    have member := List.mem_of_find?_eq_some selected
    have keys := List.find?_some selected
    simp only [Bool.and_eq_true, beq_iff_eq] at keys
    exact List.mem_map.mpr ⟨row, List.mem_reverse.mp member, by simp [keys.1, keys.2, equal]⟩
  case openMiss.openMiss caller keys id revision =>
    rcases denotes with ⟨row, selected, idEqual, revisionEqual⟩
    have member := List.mem_of_find?_eq_some selected
    have properties := List.find?_some selected
    simp only [Bool.and_eq_true, beq_iff_eq] at properties
    exact List.mem_map.mpr ⟨row, (List.mem_filter.mp member).1, by
      simp [properties.1.1.1, properties.1.2, idEqual, revisionEqual]⟩
  case idempotency.idempotency caller key row =>
    rcases denotes with ⟨origin, selected, equal⟩
    have member := List.mem_of_find?_eq_some selected
    have properties := List.find?_some selected
    simp only [Bool.and_eq_true, beq_iff_eq] at properties
    exact List.mem_flatMap.mpr ⟨origin, member, List.mem_map.mpr ⟨key,
      by simp [properties.2], by simp [properties.1.1, equal]⟩⟩

private def atomLt : KeyAtom → KeyAtom → Prop
  | .absent, .text _ | .absent, .number _ | .text _, .number _ => True
  | .text a, .text b => a < b
  | .number a, .number b => a < b
  | _, _ => False

private def lexLt : List KeyAtom → List KeyAtom → Prop
  | [], _ :: _ => True
  | a :: as, b :: bs => atomLt a b ∨ (a = b ∧ lexLt as bs)
  | _, _ => False

private theorem atomIrrefl (a : KeyAtom) : ¬ atomLt a a := by
  cases a <;> simp [atomLt]

private theorem atomTrans {a b c : KeyAtom} (first : atomLt a b) (second : atomLt b c) :
    atomLt a c := by
  cases a <;> cases b <;> cases c <;> simp_all [atomLt]
  · exact String.lt_trans first second
  · omega

private theorem atomTrichotomy (a b : KeyAtom) : atomLt a b ∨ a = b ∨ atomLt b a := by
  cases a <;> cases b <;> simp [atomLt]
  · exact Std.lt_trichotomy _ _
  · omega

private theorem lexIrrefl (a : List KeyAtom) : ¬ lexLt a a := by
  induction a with
  | nil => simp [lexLt]
  | cons head tail ih => simp [lexLt, atomIrrefl, ih]

private theorem lexTrans {a b c : List KeyAtom} (first : lexLt a b) (second : lexLt b c) :
    lexLt a c := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [lexLt]
  | cons head tail ih =>
    cases b <;> cases c <;> simp_all [lexLt]
    grind [atomTrans]

private theorem lexTrichotomy (a b : List KeyAtom) : lexLt a b ∨ a = b ∨ lexLt b a := by
  induction a generalizing b with
  | nil => cases b <;> simp [lexLt]
  | cons head tail ih =>
    cases b with
    | nil => simp [lexLt]
    | cons other rest =>
      have atoms := atomTrichotomy head other
      have tails := ih rest
      simp only [lexLt, List.cons.injEq]
      grind

private theorem optionAtoms (a b : Option String) :
    atomLt (optionAtom a) (optionAtom b) ↔ AtomLess (optionAtom a) (optionAtom b) := by
  cases a <;> cases b <;> rfl

private theorem optionAtomsInjective {a b : Option String}
    (equal : optionAtom a = optionAtom b) : a = b := by
  cases a <;> cases b <;> simp_all [optionAtom]

theorem indexOrdering {state : State} {kind : IndexKind} {first second : IndexItem}
    (left : IndexDenotes state kind first) (right : IndexDenotes state kind second) :
    lexLt (indexKey first) (indexKey second) ↔ KeyLess (indexKey first) (indexKey second) := by
  cases kind <;> cases first <;> cases second <;> simp_all only [IndexDenotes]
  all_goals simp only [indexKey, entryKey, lexLt, KeyLess, optionAtoms]
  all_goals rfl

private theorem entryExt {a b : EntryId} (id : a.id = b.id) (revision : a.revision = b.revision) :
    a = b := by
  cases a
  cases b
  simp_all

private theorem keysExt {a b : Keys} (spec : a.spec = b.spec) (artifact : a.artifact = b.artifact)
    (statement : a.statement = b.statement) : a = b := by
  cases a
  cases b
  simp_all

theorem indexKeyInjective {state : State} {kind : IndexKind} {first second : IndexItem}
    (left : IndexDenotes state kind first) (right : IndexDenotes state kind second)
    (equal : indexKey first = indexKey second) : first = second := by
  cases kind <;> cases first <;> cases second <;>
    simp_all [IndexDenotes, indexKey, entryKey]
  all_goals grind [optionAtomsInjective, entryExt, keysExt]

private theorem lexAsymm {a b : List KeyAtom} (less : lexLt a b) : ¬ lexLt b a :=
  fun reverse => lexIrrefl a (lexTrans less reverse)

private theorem notLexTrans (a b c : List KeyAtom) (first : ¬ lexLt b a)
    (second : ¬ lexLt c b) : ¬ lexLt c a := by
  intro reverse
  rcases lexTrichotomy a b with less | equal | less
  · exact second (lexTrans reverse less)
  · exact second (equal ▸ reverse)
  · exact first less

theorem eraseDupsNodup {α : Type} [BEq α] [LawfulBEq α] (items : List α) :
    items.eraseDups.Nodup := by
  cases items with
  | nil => simp
  | cons head tail =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · intro member
      have different := (List.mem_filter.mp (List.mem_eraseDups.mp member)).2
      simp at different
    · exact eraseDupsNodup (tail.filter fun item => !item == head)
termination_by items.length
decreasing_by
  have bound := List.length_filter_le (fun item => !item == head) tail
  simp only [List.length_cons]
  omega

private noncomputable def indexWitness (state : State) (kind : IndexKind) : List IndexItem := by
  classical
  exact ((support state kind).filter fun item => decide (IndexDenotes state kind item)).eraseDups
    |>.mergeSort (fun a b => decide (¬ lexLt (indexKey b) (indexKey a)))

private theorem indexWitnessMem (state : State) (kind : IndexKind) (item : IndexItem) :
    item ∈ indexWitness state kind ↔ IndexDenotes state kind item := by
  classical
  simp only [indexWitness, List.mem_mergeSort, List.mem_eraseDups, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨And.right, fun denotes => ⟨finiteIndexSupport denotes, denotes⟩⟩

private theorem indexWitnessExact (state : State) (kind : IndexKind) :
    IndexExact state kind (indexWitness state kind) := by
  classical
  let candidates := ((support state kind).filter fun item => decide (IndexDenotes state kind item))
  have unique : (indexWitness state kind).Nodup := (eraseDupsNodup candidates).perm
    (List.mergeSort_perm candidates.eraseDups _).symm
  have mappedUnique : ((indexWitness state kind).map indexKey).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun left right distinct equal =>
      distinct (indexKeyInjective ((indexWitnessMem state kind _).mp left)
        ((indexWitnessMem state kind _).mp right) equal)) unique
  have sorted := List.pairwise_mergeSort
    (le := fun a b : IndexItem => decide (¬ lexLt (indexKey b) (indexKey a)))
    (by
      intro a b c first second
      simp only [decide_eq_true_eq] at first second ⊢
      exact notLexTrans _ _ _ first second)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases reverse : lexLt (indexKey b) (indexKey a)
      · exact Or.inr (lexAsymm reverse)
      · exact Or.inl reverse) candidates.eraseDups
  change (indexWitness state kind).Pairwise
    (fun a b => decide (¬ lexLt (indexKey b) (indexKey a)) = true) at sorted
  simp only [decide_eq_true_eq] at sorted
  refine ⟨mappedUnique, ?_, indexWitnessMem state kind⟩
  apply List.Pairwise.imp_of_mem (p := sorted.and unique)
  intro a b left right ordering
  have denotedA := (indexWitnessMem state kind a).mp left
  have denotedB := (indexWitnessMem state kind b).mp right
  apply (indexOrdering denotedA denotedB).mp
  rcases lexTrichotomy (indexKey a) (indexKey b) with less | equal | reverse
  · exact less
  · exact False.elim (ordering.2 (indexKeyInjective denotedA denotedB equal))
  · exact False.elim (ordering.1 reverse)

private theorem strictSortedUnique {α : Type} (relation : α → α → Prop)
    (asymm : ∀ a b, relation a b → ¬ relation b a) (first second : List α)
    (left : first.Pairwise relation) (right : second.Pairwise relation)
    (members : ∀ item, item ∈ first ↔ item ∈ second) : first = second := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => rfl
    | cons head tail => exact False.elim (by simpa using (members head).mpr (by simp))
  | cons head tail ih =>
    cases second with
    | nil => exact False.elim (by simpa using (members head).mp (by simp))
    | cons other rest =>
      have memberHead := (members head).mp (by simp)
      have memberOther := (members other).mpr (by simp)
      simp only [List.mem_cons] at memberHead memberOther
      have heads : head = other := by
        rcases memberHead with equal | inRest
        · exact equal
        · rcases memberOther with equal | inTail
          · exact equal.symm
          · exact False.elim (asymm head other
              ((List.pairwise_cons.mp left).1 other inTail)
              ((List.pairwise_cons.mp right).1 head inRest))
      subst other
      have headNotTail : head ∉ tail := fun member => asymm head head
        ((List.pairwise_cons.mp left).1 head member)
        ((List.pairwise_cons.mp left).1 head member)
      have headNotRest : head ∉ rest := fun member => asymm head head
        ((List.pairwise_cons.mp right).1 head member)
        ((List.pairwise_cons.mp right).1 head member)
      have tails : ∀ item, item ∈ tail ↔ item ∈ rest := by
        intro item
        have same := members item
        simp only [List.mem_cons] at same
        grind
      exact congrArg (List.cons head) (ih rest left.tail right.tail tails)

theorem indexExactUnique {state : State} {kind : IndexKind} {first second : List IndexItem}
    (left : IndexExact state kind first) (right : IndexExact state kind second) :
    first = second := by
  apply strictSortedUnique (fun a b => lexLt (indexKey a) (indexKey b))
    (fun _ _ => lexAsymm) first second
  · exact List.Pairwise.imp_of_mem (fun a b less =>
      (indexOrdering ((left.2.2 _).mp a) ((left.2.2 _).mp b)).mpr less) left.2.1
  · exact List.Pairwise.imp_of_mem (fun a b less =>
      (indexOrdering ((right.2.2 _).mp a) ((right.2.2 _).mp b)).mpr less) right.2.1
  · exact fun item => (left.2.2 item).trans (right.2.2 item).symm

theorem indexModelExact : FvapiSpec.StoreCoherence.IndexModelExact := by
  intro state kind _
  exact ⟨indexWitness state kind, indexWitnessExact state kind,
    fun _ other => indexExactUnique (indexWitnessExact state kind) other⟩

end FvapiProof.Store.Model
