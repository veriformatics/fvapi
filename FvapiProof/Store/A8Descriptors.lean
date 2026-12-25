import FvapiProof.Store.A5Basis
import Fvapi.Store.DescriptorPoints

/-! Store walks SW-A8 (`docs/contracts/U4A-storewalk.md` `| SW-A8 |`): the descriptor twins = the
frozen decisions on every serial prestate `pre` of an exact root (`GenExact gens base`).
`committedChallengeA8_eq`: the committed index holds the receipt's exact challenge key ⟺
`CommittedChallenge pre receipt` (`challenge_hit_iff` + `committedChallenge_iff`, through the
selected witness `challenge_selected`). A hit names a root of a committed event (`GenExact`); that
family-7 root makes the event's command "provision" (`Event.Valid`) and its ref an installed
descriptor (`AuthorityExact`: the stored refs are a permutation of the authority's roots), at a
generation ≤ the base's (`BasisExact`'s groups 1 … generation) = `pre`'s (`Stamped`). Conversely
a qualifying event is committed: a NEW event sits at generation + 1 (`Stamped`), so a batch's own
provision never qualifies. `descriptorHasA8_eq`: the index or the NEW key set holds a ref's key ⟺
the ref is among `pre`'s descriptors (committed roots ∪ NEW roots = every root).
Premises = theorem arguments. C06: `GenExact gens base` + `BasisExact bi base` + `Stamped base pre`
+ `pre` valid. C09: `GenExact gens base` + `base`'s authority a prefix of `pre`'s + `pre` valid
(`Event.Valid` + `AuthorityExact` = conjuncts of that validity). -/
namespace FvapiProof.Store.A8Descriptors

open Fvapi.Store FvapiProof.Store.N6Index FvapiProof.Store.A5Basis

/-! ### The NEW descriptor key set -/

theorem note_contains (set : KeySet) (root : LogicalRef) (ref : AnyRecordRef) :
    (set.note root).contains (genKey (.descriptor ref)) = true ↔
      set.contains (genKey (.descriptor ref)) = true ∨ root = .descriptor ref := by
  cases root with
  | descriptor other =>
    show (set.insert (genKey (.descriptor other))).contains _ = true ↔ _
    rw [Std.TreeSet.contains_insert, Bool.or_eq_true, beq_iff_eq, genCompare_eq]
    constructor
    · rintro (same | held)
      · exact Or.inr (genKey_inj same)
      · exact Or.inl held
    · rintro (held | same)
      · exact Or.inr held
      · exact Or.inl (congrArg genKey same)
  | _ =>
    show set.contains _ = true ↔ _
    simp

theorem roots_contains (set : KeySet) (roots : List LogicalRef) (ref : AnyRecordRef) :
    (roots.foldl KeySet.note set).contains (genKey (.descriptor ref)) = true ↔
      set.contains (genKey (.descriptor ref)) = true ∨ LogicalRef.descriptor ref ∈ roots := by
  induction roots generalizing set with
  | nil => simp
  | cons root rest ih =>
    rw [List.foldl_cons, ih, note_contains, List.mem_cons]
    constructor
    · rintro ((held | same) | later)
      · exact Or.inl held
      · exact Or.inr (Or.inl same.symm)
      · exact Or.inr (Or.inr later)
    · rintro (held | same | later)
      · exact Or.inl (Or.inl held)
      · exact Or.inl (Or.inr same.symm)
      · exact Or.inr later

/-- The observed set holds a descriptor's key iff it did, or an observed event carries that
descriptor root. -/
theorem observe_contains (set : KeySet) (events : List Event) (ref : AnyRecordRef) :
    (set.observe events).contains (genKey (.descriptor ref)) = true ↔
      set.contains (genKey (.descriptor ref)) = true ∨
        ∃ event ∈ events, LogicalRef.descriptor ref ∈ event.roots := by
  induction events generalizing set with
  | nil => simp [KeySet.observe]
  | cons event rest ih =>
    unfold KeySet.observe at ih ⊢
    rw [List.foldl_cons, ih, roots_contains]
    constructor
    · rintro ((held | here) | ⟨later, member, root⟩)
      · exact Or.inl held
      · exact Or.inr ⟨event, List.mem_cons.mpr (Or.inl rfl), here⟩
      · exact Or.inr ⟨later, List.mem_cons.mpr (Or.inr member), root⟩
    · rintro (held | ⟨found, member, root⟩)
      · exact Or.inl (Or.inl held)
      · rcases List.mem_cons.mp member with same | member
        · exact Or.inl (Or.inr (same ▸ root))
        · exact Or.inr ⟨found, member, root⟩

theorem observe_observe (set : KeySet) (xs ys : List Event) :
    (set.observe xs).observe ys = set.observe (xs ++ ys) := by
  simp only [KeySet.observe, List.foldl_append]

/-! ### The committed index -/

/-- An exact committed index holds a ref's key iff a committed event carries that root. -/
theorem gens_contains {gens : GenIndex} {base : State} (exact : GenExact gens base)
    (ref : LogicalRef) :
    gens.contains (genKey ref) = true ↔ ∃ event ∈ base.authority.toList, ref ∈ event.roots := by
  rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?, exact ref,
    introducedGeneration, Option.isSome_map, FvapiProof.Store.Hist.find?_eq, List.find?_isSome]
  simp only [List.contains_iff_mem]

/-- A committed event's generation ≤ the committed generation (`BasisExact`'s groups). -/
theorem committed_le {bi : BasisIndex} {base : State} (exact : BasisExact bi base) {event : Event}
    (member : event ∈ base.authority.toList) : event.generation ≤ base.generation := by
  obtain ⟨-, groups⟩ := exact
  rw [FvapiProof.Store.Hist.map_eq] at groups
  exact ((committed_mem groups event.generation).mp (List.mem_map_of_mem member)).2

/-! ### From a valid state -/

theorem mem_logicalRefs (s : FvapiSpec.Store.State) (x : FvapiSpec.Store.AnyRecordRef) :
    FvapiSpec.Store.LogicalRef.descriptor x ∈ FvapiSpec.Store.logicalRefs s ↔
      x ∈ s.descriptors := by
  simp [FvapiSpec.Store.logicalRefs]

open FvapiSpec.StoreModel in
theorem toAnyRecordRef_inj {a b : AnyRecordRef} (same : toAnyRecordRef a = toAnyRecordRef b) :
    a = b := by
  have back := congrArg fromAnyRecordRef same
  rwa [anyRecordRefRoundTrip, anyRecordRefRoundTrip] at back

open FvapiSpec.StoreModel in
/-- `AuthorityExact`: the stored descriptors = the descriptor roots of the authority. -/
theorem descriptor_mem {s : State} (valid : (toState s).Valid) (ref : AnyRecordRef) :
    ref ∈ s.descriptors.toList ↔
      ∃ event ∈ s.authority.toList, LogicalRef.descriptor ref ∈ event.roots := by
  obtain ⟨_, _, ⟨_, _, perm, _⟩, _⟩ := valid
  have refs : FvapiSpec.Store.LogicalRef.descriptor (toAnyRecordRef ref) ∈
      FvapiSpec.Store.logicalRefs (toState s) ↔ ref ∈ s.descriptors.toList := by
    rw [mem_logicalRefs]
    show toAnyRecordRef ref ∈ s.descriptors.toList.map toAnyRecordRef ↔ _
    constructor
    · intro member
      obtain ⟨other, inside, same⟩ := List.mem_map.mp member
      exact toAnyRecordRef_inj same ▸ inside
    · exact fun member => List.mem_map_of_mem member
  have roots : FvapiSpec.Store.LogicalRef.descriptor (toAnyRecordRef ref) ∈
      (toState s).authority.flatMap FvapiSpec.Store.Event.roots ↔
        ∃ event ∈ s.authority.toList, LogicalRef.descriptor ref ∈ event.roots := by
    show _ ∈ (s.authority.toList.map toEvent).flatMap FvapiSpec.Store.Event.roots ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨spec, inEvents, held⟩
      obtain ⟨event, member, rfl⟩ := List.mem_map.mp inEvents
      obtain ⟨root, inRoots, same⟩ := List.mem_map.mp held
      refine ⟨event, member, ?_⟩
      cases root with
      | descriptor other =>
        have inner : toAnyRecordRef other = toAnyRecordRef ref := by
          simpa [toLogicalRef] using same
        exact toAnyRecordRef_inj inner ▸ inRoots
      | _ => simp [toLogicalRef] at same
    · rintro ⟨event, member, held⟩
      exact ⟨toEvent event, List.mem_map_of_mem member,
        List.mem_map_of_mem (f := toLogicalRef) held⟩
  rw [← refs, ← roots]
  exact perm.mem_iff

/-- Only a provision event carries a descriptor root (`Event.Valid`'s family lists). -/
theorem provision_of_family {e : FvapiSpec.Store.Event} (valid : e.Valid)
    (seven : 7 ∈ e.roots.map FvapiSpec.Store.logicalFamily) : e.command = "provision" := by
  obtain ⟨_, _, families⟩ := valid
  split at families
  all_goals first
    | assumption
    | exact families.elim
    | (exfalso; rw [families] at seven; revert seven; decide)
    | (exfalso; rcases families with families | families <;>
        (rw [families] at seven; revert seven; decide))

open FvapiSpec.StoreModel in
theorem provision_of_descriptor {s : State} (valid : (toState s).Valid) {event : Event}
    (member : event ∈ s.authority.toList) {ref : AnyRecordRef}
    (root : LogicalRef.descriptor ref ∈ event.roots) : event.command = "provision" := by
  obtain ⟨_, _, ⟨_, _, _, _, events, _⟩, _⟩ := valid
  have inSpec : toEvent event ∈ (toState s).authority :=
    List.mem_map_of_mem (f := toEvent) member
  have seven : 7 ∈ (toEvent event).roots.map FvapiSpec.Store.logicalFamily :=
    List.mem_map.mpr ⟨toLogicalRef (.descriptor ref),
      List.mem_map_of_mem (f := toLogicalRef) root, rfl⟩
  exact provision_of_family (events _ inSpec) seven

/-! ### The twins -/

open FvapiSpec.StoreModel in
/-- The selected C09 witness of a committed index hit: the index's value is the generation of a
committed event that carries the descriptor root; that event is a provision (`Event.Valid`) at a
committed generation (`BasisExact`'s groups), its ref an installed descriptor
(`AuthorityExact`) — on any valid state whose authority extends the base's. -/
theorem challenge_selected {gens : GenIndex} {bi : BasisIndex} {base pre : State}
    (genExact : GenExact gens base) (basisExact : BasisExact bi base)
    (grown : base.authority.toList <+: pre.authority.toList) (valid : (toState pre).Valid)
    {ref : AnyRecordRef} {generation : Nat}
    (hit : gens.get? (genKey (.descriptor ref)) = some generation) :
    ∃ event ∈ base.authority.toList, event.generation = generation ∧
      event.command = "provision" ∧ generation ≤ base.generation ∧
      LogicalRef.descriptor ref ∈ event.roots ∧ ref ∈ pre.descriptors.toList := by
  obtain ⟨fresh, same⟩ := grown
  rw [genExact (.descriptor ref), introducedGeneration, FvapiProof.Store.Hist.find?_eq] at hit
  obtain ⟨event, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  have member := List.mem_of_find?_eq_some found
  have holds := List.find?_some found
  have root : LogicalRef.descriptor ref ∈ event.roots := List.contains_iff_mem.mp holds
  have inPre : event ∈ pre.authority.toList := by
    rw [← same]
    exact List.mem_append_left _ member
  exact ⟨event, member, rfl, provision_of_descriptor valid inPre root,
    committed_le basisExact member, root, (descriptor_mem valid ref).mpr ⟨event, inPre, root⟩⟩

/-- `CommittedChallenge` on a serial prestate (`Stamped base pre`, the one premise) ⟺ the
receipt's exact challenge ref is an installed descriptor and a committed provision event
(generation ≤ the prestate's) carries its root: a qualifying event of `pre` lies in the base (a
NEW event sits at generation + 1). -/
theorem committedChallenge_iff {base pre : State} (stamped : Stamped base pre)
    (receipt : Fvapi.Json.Value) :
    CommittedChallenge pre receipt ↔
      challengeRef receipt ∈ pre.descriptors.toList ∧
        ∃ event ∈ base.authority.toList, event.command = "provision" ∧
          event.generation ≤ pre.generation ∧
          LogicalRef.descriptor (challengeRef receipt) ∈ event.roots := by
  obtain ⟨added, authority, generation, -, stamps⟩ := stamped
  unfold CommittedChallenge
  constructor
  · rintro ⟨ref, installed, kind, sha, bytes, event, member, command, le, root⟩
    have named : ref = challengeRef receipt := by
      obtain ⟨k, ⟨hex⟩, size⟩ := ref
      simp only at kind sha bytes
      subst kind sha bytes
      rfl
    subst named
    have inPre := (FvapiProof.Store.Hist.mem_iff _ _).mp member
    rw [authority] at inPre
    rcases List.mem_append.mp inPre with inBase | fresh
    · exact ⟨(FvapiProof.Store.Hist.mem_iff _ _).mp installed, event, inBase, command, le, root⟩
    · exfalso
      have stamp := stamps event fresh
      omega
  · rintro ⟨installed, event, member, command, le, root⟩
    refine ⟨challengeRef receipt, (FvapiProof.Store.Hist.mem_iff _ _).mpr installed, rfl, rfl,
      rfl, event, (FvapiProof.Store.Hist.mem_iff _ _).mpr ?_, command, le, root⟩
    rw [authority]
    exact List.mem_append_left _ member

/-- A committed index hit on the receipt's challenge key ⟺ that committed witness: the hit's
selected event (`challenge_selected`) supplies the provision command, the committed generation
and the installed descriptor — never a root hit alone. Premises: `GenExact` + `BasisExact` for
`base`, `Stamped base pre`, `pre` valid. -/
theorem challenge_hit_iff {gens : GenIndex} {bi : BasisIndex} {base pre : State}
    (genExact : GenExact gens base) (basisExact : BasisExact bi base) (stamped : Stamped base pre)
    (valid : (FvapiSpec.StoreModel.toState pre).Valid) (receipt : Fvapi.Json.Value) :
    gens.contains (genKey (.descriptor (challengeRef receipt))) = true ↔
      challengeRef receipt ∈ pre.descriptors.toList ∧
        ∃ event ∈ base.authority.toList, event.command = "provision" ∧
          event.generation ≤ pre.generation ∧
          LogicalRef.descriptor (challengeRef receipt) ∈ event.roots := by
  obtain ⟨added, authority, generation, -, -⟩ := stamped
  have grown : base.authority.toList <+: pre.authority.toList := by
    rw [authority]
    exact List.prefix_append _ _
  constructor
  · intro hit
    rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?] at hit
    obtain ⟨selected, found⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨event, member, rfl, command, le, root, installed⟩ :=
      challenge_selected genExact basisExact grown valid found
    exact ⟨installed, event, member, command, by rw [generation]; exact le, root⟩
  · rintro ⟨-, event, member, -, -, root⟩
    exact (gens_contains genExact _).mpr ⟨event, member, root⟩

/-- SW-A8 C06: the committed descriptor point = the frozen `CommittedChallenge` decision on a
valid serial prestate `pre` stamped over `base` (`Stamped`), for an index + basis groups exact for
`base` (`GenExact`, `BasisExact`). -/
theorem committedChallengeA8_eq {gens : GenIndex} {bi : BasisIndex} {base pre : State}
    (genExact : GenExact gens base) (basisExact : BasisExact bi base) (stamped : Stamped base pre)
    (valid : (FvapiSpec.StoreModel.toState pre).Valid) (receipt : Fvapi.Json.Value) :
    committedChallengeA8 gens receipt = Decidable.decide (CommittedChallenge pre receipt) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  exact (challenge_hit_iff genExact basisExact stamped valid receipt).trans
    (committedChallenge_iff stamped receipt).symm

/-- SW-A8 C09: the committed index or the NEW key set = the frozen membership decision, on a
valid state whose authority extends the exact root's `base` (the committed descriptor roots ∪ the
NEW descriptor roots = exactly the state's stored descriptors: `AuthorityExact`'s descriptor
projection; roots of other families enter neither set). -/
theorem descriptorHasA8_eq {gens : GenIndex} {base pre : State} (genExact : GenExact gens base)
    (grown : base.authority.toList <+: pre.authority.toList)
    (valid : (FvapiSpec.StoreModel.toState pre).Valid) (ref : AnyRecordRef) :
    descriptorHasA8 gens (({} : KeySet).observe (pre.authority.drop base.authority.length)) ref =
      Decidable.decide (ref ∈ pre.descriptors) := by
  obtain ⟨fresh, same⟩ := grown
  have drop : pre.authority.drop base.authority.length = fresh := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← same, List.drop_left]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, FvapiProof.Store.Hist.mem_iff, descriptor_mem valid, ← same]
  unfold descriptorHasA8
  rw [drop, Bool.or_eq_true, gens_contains genExact, observe_contains,
    Std.TreeSet.contains_emptyc]
  constructor
  · rintro (⟨event, member, root⟩ | absurd | ⟨event, member, root⟩)
    · exact ⟨event, List.mem_append_left _ member, root⟩
    · cases absurd
    · exact ⟨event, List.mem_append_right _ member, root⟩
  · rintro ⟨event, member, root⟩
    rcases List.mem_append.mp member with inBase | inFresh
    · exact Or.inl ⟨event, inBase, root⟩
    · exact Or.inr (Or.inr ⟨event, inFresh, root⟩)

end FvapiProof.Store.A8Descriptors
