import FvapiProof.Store.WriterCarry
import FvapiProof.Store.StartupGroups
import FvapiProof.Store.TraversalComplete
import FvapiProof.Store.SurfaceDecision
import FvapiProof.Store.LiveSeal

open private Fvapi.Store.CandidateData.objects Fvapi.Store.objectAddress
  from Fvapi.Store.Candidates

/-! What the committed logical roots mean in the writer's own world. One accepted decision adds the
roots its construction check established; the earlier ones keep what they had, since state,
bindings and bytes only grow. -/
namespace FvapiProof.Store.WriterLogical

open FvapiSpec.Store Fvapi.Json
open FvapiProof.Store.StartupStep (Grows)
open FvapiProof.Store.SnapshotLocal (Agree reach_forward reach_backward closure_transfer
  meaning_transfer cross_transfer)
open FvapiProof.Store.StartupCongruence (EntriesAdmitted)

section Closures

variable {hash : Hash} {w w' : World} {xs ys : List ObjectRef}

theorem reach_mono (sub : ∀ r ∈ xs, Reachable w ys r) {r : ObjectRef}
    (reached : Reachable w xs r) : Reachable w ys r := by
  induction reached with
  | root member => exact sub _ member
  | child _ edge ih => exact .child ih edge

theorem reach_append {r : ObjectRef} :
    Reachable w (xs ++ ys) r ↔ Reachable w xs r ∨ Reachable w ys r := by
  constructor
  · intro reached
    induction reached with
    | root member =>
      rcases List.mem_append.mp member with left | right
      · exact .inl (.root left)
      · exact .inr (.root right)
    | child _ edge ih =>
      rcases ih with left | right
      · exact .inl (.child left edge)
      · exact .inr (.child right edge)
  · rintro (left | right)
    · exact reach_mono (fun r member => .root (List.mem_append_left _ member)) left
    · exact reach_mono (fun r member => .root (List.mem_append_right _ member)) right

/-- What lies below a part of a valid closure is a valid closure. -/
theorem closure_sub (closed : ClosureValid hash w ys) (sub : ∀ r ∈ xs, Reachable w ys r) :
    ClosureValid hash w xs := by
  classical
  obtain ⟨closure, once, exact_, stored, rank, ranked⟩ := closed
  refine ⟨closure.filter (fun r => decide (Reachable w xs r)), once.filter _, ?_, ?_, rank, ?_⟩
  · intro ref
    simp only [List.mem_filter, decide_eq_true_eq, exact_]
    exact ⟨fun both => both.2, fun reached => ⟨reach_mono sub reached, reached⟩⟩
  · intro ref member
    exact stored ref (List.mem_filter.mp member).1
  · intro parent member child edge
    exact ranked parent (List.mem_filter.mp member).1 child edge

private theorem rank_bound (rank : ObjectRef → Nat) :
    ∀ refs : List ObjectRef, ∃ bound, ∀ r ∈ refs, rank r < bound
  | [] => ⟨0, by simp⟩
  | r :: rest => by
    obtain ⟨bound, below⟩ := rank_bound rank rest
    refine ⟨max bound (rank r + 1), fun x member => ?_⟩
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · have := below x later
      omega

theorem closure_append (left : ClosureValid hash w xs) (right : ClosureValid hash w ys) :
    ClosureValid hash w (xs ++ ys) := by
  classical
  obtain ⟨first, firstOnce, firstExact, firstStored, rank, ranked⟩ := left
  obtain ⟨second, secondOnce, secondExact, secondStored, rank', ranked'⟩ := right
  obtain ⟨bound, below⟩ := rank_bound rank first
  refine ⟨first ++ second.filter (fun r => decide (r ∉ first)), ?_, ?_, ?_,
    fun r => if r ∈ first then rank r else bound + rank' r, ?_⟩
  · refine List.nodup_append.mpr ⟨firstOnce, secondOnce.filter _, ?_⟩
    intro a inFirst b inSecond same
    subst same
    have apart := (List.mem_filter.mp inSecond).2
    simp only [decide_eq_true_eq] at apart
    exact apart inFirst
  · intro ref
    constructor
    · intro member
      rcases List.mem_append.mp member with a | b
      · exact reach_append.mpr (.inl ((firstExact ref).mp a))
      · exact reach_append.mpr (.inr ((secondExact ref).mp (List.mem_filter.mp b).1))
    · intro reached
      by_cases inside : ref ∈ first
      · exact List.mem_append_left _ inside
      · rcases reach_append.mp reached with a | b
        · exact absurd ((firstExact ref).mpr a) inside
        · exact List.mem_append_right _
            (List.mem_filter.mpr ⟨(secondExact ref).mpr b, by simpa using inside⟩)
  · intro ref member
    rcases List.mem_append.mp member with a | b
    · exact firstStored ref a
    · exact secondStored ref (List.mem_filter.mp b).1
  · intro parent member child edge
    by_cases inside : parent ∈ first
    · have childIn : child ∈ first :=
        (firstExact child).mpr (.child ((firstExact parent).mp inside) edge)
      simp only [inside, childIn, ↓reduceIte]
      exact ranked parent inside child edge
    · have parentIn : parent ∈ second := by
        rcases List.mem_append.mp member with a | b
        · exact absurd a inside
        · exact (List.mem_filter.mp b).1
      by_cases childIn : child ∈ first
      · simp only [inside, childIn, ↓reduceIte]
        have := below child childIn
        omega
      · simp only [inside, childIn, ↓reduceIte]
        have := ranked' parent parentIn child edge
        omega

theorem stored_reach (closed : ClosureValid hash w xs) {r : ObjectRef}
    (reached : Reachable w xs r) : Stored hash w r := by
  obtain ⟨closure, _, exact_, stored, _⟩ := closed
  exact stored r ((exact_ r).mpr reached)

/-- A world that only gained objects. -/
structure WorldGrows (w w' : World) : Prop where
  bytes : ∀ ref held, w.bytes ref = some held → w'.bytes ref = some held
  records : ∀ ref payload, w.records ref = some payload → w'.records ref = some payload

theorem agree_of_grows (closed : ClosureValid hash w xs) (grows : WorldGrows w w') :
    Agree w w' (Reachable w xs) := by
  constructor
  · intro ref reached
    obtain ⟨_, held, found, _⟩ := stored_reach closed reached
    rw [found, grows.bytes ref held found]
  · intro ref reached
    obtain ⟨_, _, _, _, _, payload, record, _⟩ := stored_reach closed reached
    rw [record, grows.records ref payload record]

/-- What a visit read is what its source world holds. -/
theorem cache_agrees {observed : ObjectObservations} {cache : ReadCache} {reads : List ObjectKey}
    {world : World} (law : Traversal.SourceWorld observed w)
    (visited : VisitList hash observed [] xs (.ok cache) reads)
    (bound : CacheWorld cache world) (closed : ClosureValid hash world xs) :
    Agree world w (Reachable world xs) := by
  obtain ⟨rank, limit, good, _⟩ := Traversal.visit_list_closed hash observed w law xs []
    (fun _ => 0) 0 (Traversal.closed_cache_empty hash observed w xs) xs
    (fun _ member => .root member) cache reads visited
  have bytes : ∀ ref held, world.bytes ref = some held → w.bytes ref = some held := by
    intro ref held found
    rw [bound.1 ref] at found
    obtain ⟨item, selected, same⟩ := Option.map_eq_some_iff.mp found
    unfold cached at selected
    have member := List.mem_of_find?_eq_some selected
    have key : item.key = objectKey ref := by simpa using List.find?_some selected
    have read := good.aligned item member
    rw [key] at read
    rw [law.bytes ref, read, ← same]
  refine agree_of_grows closed ⟨bytes, ?_⟩
  intro ref payload found
  obtain ⟨held, present, outcome⟩ := (bound.2 ref payload).mp found
  exact (law.records ref payload).mpr
    ⟨held, bytes _ _ present, (Formats.envelope_success_exact ref.kind payload held).mp outcome⟩

end Closures

/-- The stored references of a state's authority roots. -/
def rootRefs (s : State) (A : AddressMap) : List ObjectRef :=
  (s.authority.flatMap Event.roots).map fun logical => .record (A logical)

/-- The logical half of `Representation`: below the authority's roots everything is stored, means
its typed record and agrees across records. -/
structure LogicalRep (hash : Hash) (s : State) (A : AddressMap) (w : World) : Prop where
  closure : ClosureValid hash w (rootRefs s A)
  meaning : ∀ logical ∈ s.authority.flatMap Event.roots, ∃ p, Meaning s A w logical (A logical) p
  cross : ∀ ref, Reachable w (rootRefs s A) (.record ref) →
    ∀ p, w.records ref = some p → CrossRecord hash s w ref.kind p
  callers : StructuralCallerExact s.founder w (rootRefs s A)

section Step

variable {hash : Hash} {w w' : World} {s s' : State} {A A' : AddressMap}

theorem rootRefs_congr (agree : StartupCongruence.Agree A A' (s.authority.flatMap Event.roots)) :
    rootRefs s A = rootRefs s A' :=
  List.map_congr_left fun logical member => by rw [agree logical member]

/-- A grown state, a grown address map + a world that agrees below the old roots keep them; the
roots added at the grown state come with their own facts. -/
theorem LogicalRep.extend {added : List LogicalRef} (rep : LogicalRep hash s A w)
    (valid : s.Valid) (admitted : EntriesAdmitted s) (grows : Grows s s')
    (founder : s.founder = s'.founder)
    (agree : StartupCongruence.Agree A A' (s.authority.flatMap Event.roots))
    (world : Agree w w' (Reachable w (rootRefs s A)))
    (roots : s'.authority.flatMap Event.roots = s.authority.flatMap Event.roots ++ added)
    (closure : ClosureValid hash w' (added.map fun logical => .record (A' logical)))
    (meaning : ∀ logical ∈ added, ∃ p, Meaning s' A' w' logical (A' logical) p)
    (cross : ∀ ref, Reachable w' (added.map fun logical => .record (A' logical)) (.record ref) →
      ∀ p, w'.records ref = some p → CrossRecord hash s' w' ref.kind p)
    (callers : StructuralCallerExact s'.founder w'
      (added.map fun logical => .record (A' logical))) : LogicalRep hash s' A' w' := by
  have split : rootRefs s' A' = rootRefs s A ++ added.map fun logical => .record (A' logical) := by
    rw [rootRefs_congr agree]
    simp only [rootRefs, roots, List.map_append]
  constructor
  · rw [split]
    exact closure_append (closure_transfer world rep.closure) closure
  · intro logical member
    rw [roots] at member
    rcases List.mem_append.mp member with old | new
    · obtain ⟨p, means⟩ := rep.meaning logical old
      have here := StartupCongruence.meaning_congr_admitted valid admitted agree old means
      rw [agree logical old] at here
      have below : Reachable w (rootRefs s A) (.record (A' logical)) := by
        rw [← agree logical old]
        exact .root (List.mem_map_of_mem old)
      exact ⟨p, WriterCarry.meaning_grows grows founder
        (meaning_transfer world rep.closure below here)⟩
    · exact meaning logical new
  · intro ref reached p found
    rw [split] at reached
    rcases reach_append.mp reached with old | new
    · have back := reach_backward world old
      have here : w.records ref = some p := by
        rw [world.records ref back]
        exact found
      exact WriterCarry.cross_grows grows
        (cross_transfer world rep.closure back here (rep.cross ref back p here))
    · exact cross ref new p found
  · intro ref reached structural p found
    rw [split] at reached
    rcases reach_append.mp reached with old | new
    · have back := reach_backward world old
      have here : w.records ref = some p := by
        rw [world.records ref back]
        exact found
      rw [← founder]
      exact rep.callers ref back structural p here
    · exact callers ref new structural p found

/-- The same roots at a grown state, address map + world. -/
theorem LogicalRep.carry (rep : LogicalRep hash s A w) (valid : s.Valid)
    (admitted : EntriesAdmitted s) (grows : Grows s s') (founder : s.founder = s'.founder)
    (agree : StartupCongruence.Agree A A' (s.authority.flatMap Event.roots))
    (world : Agree w w' (Reachable w (rootRefs s A))) (same : s'.authority = s.authority) :
    LogicalRep hash s' A' w' := by
  refine rep.extend (added := []) valid admitted grows founder agree world (by rw [same]; simp)
    ⟨[], by simp, fun ref => ⟨by simp, fun reached => ?_⟩, by simp, fun _ => 0, by simp⟩
    (by simp) (fun ref reached => ?_) (fun ref reached => ?_)
  all_goals
    have none : ∀ r, ¬ Reachable w' (([] : List LogicalRef).map fun logical =>
        ObjectRef.record (A' logical)) r := by
      intro r reached
      induction reached with
      | root member => simp at member
      | child _ _ ih => exact ih
    exact absurd reached (none _)

/-- An accepted decision establishes the logical half for its new roots + keeps the earlier ones. -/
theorem decision_carries {policy : OwnerPolicy} {input : CheckedInput} {effect : Effect}
    {reads : List ObjectKey} (decided : PublicDecision policy hash input (.ok effect) reads)
    (law : Traversal.SourceWorld input.objects w') (rep : LogicalRep hash input.before A w)
    (valid : input.before.Valid) (admitted : EntriesAdmitted input.before)
    (agree : StartupCongruence.Agree A input.address
      (input.before.authority.flatMap Event.roots))
    (world : Agree w w' (Reachable w (rootRefs input.before A))) :
    LogicalRep hash effect.state input.address w' ∧ EntriesAdmitted effect.state := by
  cases decided with
  | @effect proposal result cache _ applied visited constructed =>
    obtain ⟨read, bound, closed, _, meanings, _, crosses, _, callers⟩ := constructed
    have grows := StartupStep.grows_apply applied
    have founder := (StartupIdentity.apply_identity applied).2
    obtain ⟨events, authority⟩ := grows.2.2.2.2.2.2.2.2
    have fresh : proposal.authority.drop input.before.authority.length = events := by
      rw [← authority, List.drop_left]
    have here := cache_agrees law visited bound closed
    have whole := closure_transfer here closed
    have sub : ∀ r ∈ (events.flatMap Event.roots).map
        (fun logical => ObjectRef.record (input.address logical)),
        r ∈ candidateRoots input proposal := by
      intro r member
      unfold candidateRoots
      rw [fresh]
      exact List.mem_append_right _ member
    have below : ∀ ref, Reachable w' ((events.flatMap Event.roots).map
        (fun logical => ObjectRef.record (input.address logical))) (.record ref) →
        ∀ p, w'.records ref = some p →
          Reachable read (candidateRoots input proposal) (.record ref) ∧
            read.records ref = some p := by
      intro ref reached p found
      have back := reach_backward here
        (reach_mono (fun r member => .root (sub r member)) reached)
      exact ⟨back, by rw [here.records ref back]; exact found⟩
    refine ⟨rep.extend valid admitted grows founder.symm agree world
      (by rw [← authority, List.flatMap_append])
      (closure_sub whole fun r member => .root (sub r member)) ?_ ?_ ?_,
      StartupCongruence.apply_entries applied admitted⟩
    · intro logical member
      obtain ⟨p, means⟩ := meanings logical (by rw [fresh]; exact member)
      exact ⟨p, meaning_transfer here closed
        (.root (sub _ (List.mem_map.mpr ⟨logical, member, rfl⟩))) means⟩
    · intro ref reached p found
      obtain ⟨back, held⟩ := below ref reached p found
      exact cross_transfer here closed back held (crosses ref back p held)
    · intro ref reached structural p found
      obtain ⟨back, held⟩ := below ref reached p found
      exact (callers ref back structural p held).trans founder.symm

end Step

section Writer

open FvapiSpec.Store.Formats FvapiSpec.StoreModel

/-- The writer's observations + its world are one source. -/
theorem data_source_world (data : Fvapi.Store.CandidateData) :
    Traversal.SourceWorld (fun key => Convert.source (data.observe (Convert.keyBack key)))
      (Convert.world data.world) := by
  constructor
  · intro reference
    simp only [Convert.world, Fvapi.Store.CandidateData.world, Fvapi.Store.CandidateData.observe,
      Formats.key_back_of_object]
    cases (Fvapi.Store.CandidateData.objects data).get?
      (Fvapi.Store.objectAddress (Convert.keyBack (objectKey reference))) <;> rfl
  · intro reference payload
    let held? := (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress
      (Fvapi.Store.objectKey (.record (Convert.recordBack reference))))
    have records : (Convert.world data.world).records reference = held?.bind fun bytes =>
        (Fvapi.Store.decodeRecord (Convert.kindBack reference.kind) bytes).toOption := rfl
    have bytes : (Convert.world data.world).bytes (.record reference) = held?.map toBytes := rfl
    rw [records, bytes]
    cases held? with
    | none => simp
    | some held =>
      have exact_ := Formats.decode_record_exact (Convert.kindBack reference.kind) (toBytes held)
        (.ok payload)
      simp only [Formats.kind_forward, FvapiSpec.StoreModel.bytesRoundTrip] at exact_
      simp only [Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
      rw [← Formats.envelope_success_exact reference.kind payload (toBytes held), ← exact_]
      cases Fvapi.Store.decodeRecord (Convert.kindBack reference.kind) held <;>
        simp [Except.mapError, Except.toOption]

theorem world_grows {a b : Fvapi.Store.CandidateData} (keeps : LiveSeal.Keeps a b) :
    WorldGrows (Convert.world a.world) (Convert.world b.world) := by
  have first := data_source_world a
  have second := data_source_world b
  have bytes : ∀ ref held, (Convert.world a.world).bytes ref = some held →
      (Convert.world b.world).bytes ref = some held := by
    intro ref held found
    rw [first.bytes ref] at found
    rw [second.bytes ref]
    cases seen : a.observe (Convert.keyBack (objectKey ref)) with
    | bytes value =>
      rw [keeps _ _ seen]
      simpa only [seen] using found
    | _ => simp [seen, Convert.source] at found
  refine ⟨bytes, fun ref payload found => ?_⟩
  obtain ⟨held, present, encoding⟩ := (first.records ref payload).mp found
  exact (second.records ref payload).mpr ⟨held, bytes _ _ present, encoding⟩

end Writer

end FvapiProof.Store.WriterLogical
