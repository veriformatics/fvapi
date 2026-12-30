import FvapiProof.Store.K2CleanStartup
import FvapiProof.Store.WriterLogical
import FvapiProof.Store.WriterStreams

open private Fvapi.Store.viewValue Fvapi.Store.compatibility from Fvapi.Store.Seal

/-! The record laws below a generation. `Sound r`: every record `r` reaches agrees with the records
it names, and the founder owns every structural one. It holds for a record from its own law + its
references, survives growth, and holds for the logical roots by the logical half; so the seal
establishes it for the records it writes. -/
namespace FvapiProof.Store.WriterSound

section Calculus

open FvapiSpec.Store Fvapi.Json
open FvapiProof.Store.StartupStep (Grows)
open FvapiProof.Store.SnapshotLocal (reach_backward cross_transfer)
open FvapiProof.Store.WriterLogical

variable {hash : Hash} {s s' : State} {w w' : World}

def Sound (hash : Hash) (s : State) (w : World) (r : ObjectRef) : Prop :=
  ∀ ref, Reachable w [r] (.record ref) → ∀ p, w.records ref = some p →
    CrossRecord hash s w ref.kind p ∧
      (StructuralKind ref.kind → textAt p "caller_id" = s.founder)

theorem reach_split {r : AnyRecordRef} {p : Value} (found : w.records r = some p) {x : ObjectRef}
    (reached : Reachable w [.record r] x) :
    x = .record r ∨ ∃ c ∈ payloadEdges r.kind p, Reachable w [c] x := by
  induction reached with
  | root member => exact .inl (List.mem_singleton.mp member)
  | @child parent child _ edge ih =>
    rcases ih with same | ⟨c, inside, below⟩
    · subst same
      obtain ⟨r', p', parentAt, found', member⟩ := edge
      cases parentAt
      rw [found] at found'
      cases found'
      exact .inr ⟨child, member, .root (List.mem_singleton.mpr rfl)⟩
    · exact .inr ⟨c, inside, .child below edge⟩

/-- Nothing but the blob lies below a blob. -/
theorem sound_blob {b : BlobRef} : Sound hash s w (.blob b) := by
  intro ref reached
  have only : ∀ x, Reachable w [.blob b] x → x = .blob b := by
    intro x reached
    induction reached with
    | root member => exact List.mem_singleton.mp member
    | child _ edge ih =>
      obtain ⟨r, _, parentAt, _⟩ := edge
      rw [ih] at parentAt
      cases parentAt
  cases only _ reached

theorem sound_step {r : AnyRecordRef} {p : Value} (found : w.records r = some p)
    (law : CrossRecord hash s w r.kind p)
    (owner : StructuralKind r.kind → textAt p "caller_id" = s.founder)
    (edges : ∀ c ∈ payloadEdges r.kind p, Sound hash s w c) : Sound hash s w (.record r) := by
  intro ref reached q here
  rcases reach_split found reached with same | ⟨c, inside, below⟩
  · cases same
    rw [found] at here
    cases here
    exact ⟨law, owner⟩
  · exact edges c inside ref below q here

theorem sound_below {r r' : ObjectRef} (sound : Sound hash s w r)
    (reached : Reachable w [r] r') : Sound hash s w r' := fun ref below =>
  sound ref (reach_mono (fun x member => by rw [List.mem_singleton.mp member]; exact reached) below)

theorem sound_carry {r : ObjectRef} {xs : List ObjectRef} (sound : Sound hash s w r)
    (closed : ClosureValid hash w xs) (inside : Reachable w xs r) (grows : Grows s s')
    (founder : s.founder = s'.founder) (world : WorldGrows w w') : Sound hash s' w' r := by
  have closedR : ClosureValid hash w [r] := closure_sub closed fun x member => by
    rw [List.mem_singleton.mp member]
    exact inside
  have agree := agree_of_grows closedR world
  intro ref reached p found
  have back := reach_backward agree reached
  have here : w.records ref = some p := by
    rw [agree.records ref back]
    exact found
  obtain ⟨law, owner⟩ := sound ref back p here
  exact ⟨WriterCarry.cross_grows grows (cross_transfer agree closedR back here law),
    fun structural => by rw [← founder]; exact owner structural⟩

theorem logical_sound {A : AddressMap} (rep : LogicalRep hash s A w) {l : LogicalRef}
    (member : l ∈ s.authority.flatMap Event.roots) : Sound hash s w (.record (A l)) := by
  have below : Reachable w (rootRefs s A) (.record (A l)) :=
    .root (List.mem_map.mpr ⟨l, member, rfl⟩)
  intro ref reached p found
  have whole := reach_mono (fun x inside => by
    rw [List.mem_singleton.mp inside]
    exact below) reached
  exact ⟨rep.cross ref whole p found, fun structural => rep.callers ref whole structural p found⟩

end Calculus

section Edges

open Fvapi.Store FvapiProof.Store.K2CleanStartup FvapiProof.Store.StartupProject
open Fvapi.Json (Value)

theorem refs_members : ∀ {fields : List (String × Value)} {c : ObjectRef},
    c ∈ referencesMembers fields → ∃ kv ∈ fields, c ∈ references kv.2
  | [], _, inside => by simp [referencesMembers] at inside
  | (_, _) :: _, c, inside => by
    simp only [referencesMembers, List.mem_append] at inside
    rcases inside with here | later
    · exact ⟨_, List.mem_cons_self .., here⟩
    · obtain ⟨kv, member, found⟩ := refs_members later
      exact ⟨kv, List.mem_cons_of_mem _ member, found⟩

theorem refs_list : ∀ {xs : List Value} {c : ObjectRef}, c ∈ referencesList xs →
    ∃ x ∈ xs, c ∈ references x
  | [], _, inside => by simp [referencesList] at inside
  | _ :: _, c, inside => by
    simp only [referencesList, List.mem_append] at inside
    rcases inside with here | later
    · exact ⟨_, List.mem_cons_self .., here⟩
    · obtain ⟨x, member, found⟩ := refs_list later
      exact ⟨x, List.mem_cons_of_mem _ member, found⟩

@[simp] theorem refs_str (s : String) : references (.str s) = [] := by
  unfold references
  rfl

@[simp] theorem refs_int (n : Int) : references (.int n) = [] := by
  unfold references
  rfl

theorem refs_object {fields : List (String × Value)}
    (plain : objectRefOf (.object fields) = none) {c : ObjectRef}
    (inside : c ∈ references (.object fields)) : ∃ kv ∈ fields, c ∈ references kv.2 := by
  obtain ⟨ms, shape, perm, -, -⟩ := FvapiProof.Json.object_law fields
  rw [shape] at plain inside
  rw [p_references_obj plain] at inside
  obtain ⟨kv, member, found⟩ := refs_members inside
  exact ⟨kv, perm.mem_iff.mp member, found⟩

theorem object_plain {fields : List (String × Value)} (noHash : ∀ kv ∈ fields, kv.1 ≠ "sha256") :
    objectRefOf (.object fields) = none := by
  have absent : member (.object fields) "sha256" = none := by
    rw [member_object, List.find?_eq_none.mpr (by
      intro kv inside
      simpa using noHash kv inside)]
    rfl
  unfold objectRefOf
  rw [absent]

theorem refs_ref (r : AnyRecordRef) : references (refValue r) = [.record r] :=
  p_references_ref (FvapiProof.Store.Formats.object_ref_value r)

theorem refs_fields {fields : List (String × Value)} (noHash : ∀ kv ∈ fields, kv.1 ≠ "sha256")
    {c : ObjectRef} (inside : c ∈ references (.object fields)) :
    ∃ kv ∈ fields, c ∈ references kv.2 := refs_object (object_plain noHash) inside

theorem refs_head {h : Head} {c : ObjectRef} (inside : c ∈ references (headValue h)) :
    ∃ d, h.root = some d ∧ c = .record d.ref.erase := by
  unfold headValue at inside
  cases rootIs : h.root with
  | none =>
    rw [rootIs] at inside
    obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside
    simp only [Option.toList_none, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl <;> simp at found
  | some d =>
    rw [rootIs] at inside
    obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl
    · simp at found
    · simp at found
    · rw [refs_ref] at found
      exact ⟨d, rfl, List.mem_singleton.mp found⟩
    · simp at found

theorem refs_edge {range : Range} {blocks : Nat} {r : AnyRecordRef} {c : ObjectRef}
    (inside : c ∈ references (edgeValue range blocks r)) : c = .record r := by
  unfold edgeValue jsonObject at inside
  obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl | rfl | rfl
  · simp at found
  · simp at found
  · simp at found
  · simp at found
  · rw [refs_ref] at found
    exact List.mem_singleton.mp found

theorem refs_entry {e : EntryId} {c : ObjectRef} : c ∉ references (entryValue e) := by
  intro inside
  unfold entryValue jsonObject at inside
  obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl <;> simp at found

theorem refs_keys {k : Keys} {c : ObjectRef} : c ∉ references (keysValue k) := by
  intro inside
  unfold keysValue jsonObject at inside
  obtain ⟨kv, held, found⟩ := refs_fields (by
    intro kv inside
    simp only [optionalValue, List.mem_append, List.mem_map] at inside
    rcases inside with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp) inside
  simp only [optionalValue, List.mem_append, List.mem_map] at held
  rcases held with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp at found

theorem refs_stream {st : Stream} {c : ObjectRef} : c ∉ references (streamValue st) := by
  intro inside
  cases st <;> unfold streamValue jsonObject at inside <;>
    obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  case evidence =>
    rcases held with rfl | rfl
    · simp at found
    · exact refs_entry found
  case attempts => rcases held with rfl | rfl | rfl <;> simp at found
  case checkpoint => rcases held with rfl | rfl <;> simp at found
  all_goals
    subst held
    simp at found

/-- An event names its roots' records alone. -/
theorem refs_event {A : AddressMap} {e : Event} {c : ObjectRef}
    (inside : c ∈ references (eventValue A e)) : ∃ l ∈ e.roots, c = .record (A l) := by
  unfold eventValue jsonObject at inside
  obtain ⟨kv, held, found⟩ := refs_fields (by
    intro kv inside
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at inside
    rcases inside with (rfl | rfl | rfl | rfl) | ⟨l, _, rfl⟩
    · simp
    · simp
    · simp
    · simp
    · cases l <;> simp [rootMember]) inside
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at held
  rcases held with (rfl | rfl | rfl | rfl) | ⟨l, member, rfl⟩
  · simp at found
  · simp at found
  · simp at found
  · simp at found
  · rw [refs_ref] at found
    exact ⟨l, member, List.mem_singleton.mp found⟩

theorem refs_item {A : AddressMap} {item : IndexItem} {c : ObjectRef}
    (inside : c ∈ references (indexItemValue A item)) :
    ∃ l ∈ FvapiProof.Store.K2Clean.itemRefs item, c = .record (A l) := by
  cases item <;> unfold indexItemValue jsonObject at inside <;>
    obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  case entry | entryHead =>
    rcases held with rfl | rfl
    · exact absurd found refs_entry
    · rw [refs_ref] at found
      exact ⟨_, List.mem_singleton.mpr rfl, List.mem_singleton.mp found⟩
  case spec | digest | subject =>
    rcases held with rfl | rfl
    · simp at found
    · exact absurd found refs_entry
  case row =>
    rcases held with rfl | rfl | rfl
    · simp at found
    · simp at found
    · rw [refs_ref] at found
      exact ⟨_, List.mem_singleton.mpr rfl, List.mem_singleton.mp found⟩
  case openMiss =>
    rcases held with rfl | rfl | rfl | rfl
    · simp at found
    · exact absurd found refs_keys
    · simp at found
    · rw [refs_ref] at found
      exact ⟨_, List.mem_singleton.mpr rfl, List.mem_singleton.mp found⟩
  case idempotency =>
    rcases held with rfl | rfl | rfl | rfl
    · simp at found
    · simp at found
    · rw [refs_ref] at found
      exact ⟨_, List.mem_singleton.mpr rfl, List.mem_singleton.mp found⟩
    · simp at found

open FvapiProof.Store.F2Seal (segmentValue)

theorem refs_segment {founder : String} {st : Stream} {generation first last count : Nat}
    {items : List Value} {c : ObjectRef}
    (inside : c ∈ references (segmentValue founder st generation first last count items)) :
    ∃ v ∈ items, c ∈ references v := by
  unfold segmentValue at inside
  obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at found
  · exact absurd found refs_stream
  · simp at found
  · simp at found
  · simp at found
  · simp at found
  · rw [p_references_arr] at found
    exact refs_list found

theorem refs_node {founder : String} {d : Directory} {c : ObjectRef}
    (inside : c ∈ references (FvapiProof.Store.N4Spine.payloadOf founder d)) :
    ∃ v ∈ d.childrenValue, c ∈ references v := by
  unfold FvapiProof.Store.N4Spine.payloadOf at inside
  obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at found
  · exact absurd found refs_stream
  · simp at found
  · simp at found
  · simp at found
  · simp at found
  · simp at found
  · rw [p_references_arr] at found
    exact refs_list found

theorem refs_chunk {founder : String} {kind : IndexKind} {A : AddressMap} {items : List IndexItem}
    {c : ObjectRef}
    (inside : c ∈ references (FvapiProof.Store.K2Clean.chunkValue founder kind A items)) :
    ∃ item ∈ items, ∃ l ∈ FvapiProof.Store.K2Clean.itemRefs item, c = .record (A l) := by
  unfold FvapiProof.Store.K2Clean.chunkValue at inside
  obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl
  · simp at found
  · simp at found
  · rw [p_references_arr] at found
    obtain ⟨v, member, below⟩ := refs_list found
    obtain ⟨item, itemIn, rfl⟩ := List.mem_map.mp member
    exact ⟨item, itemIn, refs_item below⟩

theorem refs_checkpoint {founder : String} {kind : IndexKind} {state : State}
    {authority head : Head} {c : ObjectRef} (inside : c ∈ references
      (FvapiProof.Store.K2Clean.checkpointValue founder kind state authority head)) :
    (∃ d, authority.root = some d ∧ c = .record d.ref.erase) ∨
      ∃ d, head.root = some d ∧ c = .record d.ref.erase := by
  unfold FvapiProof.Store.K2Clean.checkpointValue at inside
  obtain ⟨kv, held, found⟩ := refs_fields (by simp) inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl | rfl
  · simp at found
  · simp at found
  · obtain ⟨kv, held, found⟩ := refs_fields (by simp) found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl
    · simp at found
    · exact .inl (refs_head found)
  · exact .inr (refs_head found)

theorem refs_view {view : IndexView} {c : ObjectRef}
    (inside : c ∈ references (Fvapi.Store.viewValue view)) :
    ∃ r, view.checkpoint = some r ∧ c = .record r := by
  unfold Fvapi.Store.viewValue at inside
  cases checkpointIs : view.checkpoint with
  | none =>
    rw [checkpointIs] at inside
    obtain ⟨kv, held, found⟩ := refs_fields (by simp [optionalValue]) inside
    simp only [optionalValue, Option.toList_none, List.map_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl <;> simp at found
  | some r =>
    rw [checkpointIs] at inside
    obtain ⟨kv, held, found⟩ := refs_fields (by simp [optionalValue]) inside
    simp only [optionalValue, Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl
    · simp at found
    · simp at found
    · simp at found
    · rw [refs_ref] at found
      exact ⟨r, rfl, List.mem_singleton.mp found⟩

/-- A generation's operational references: its four history roots + its views' checkpoints. -/
theorem refs_generation {founder : String} {state : State} {layout : RootLayout}
    {previous : Option AnyRecordRef} {now : Nat} {c : ObjectRef}
    (inside : c ∈ payloadEdges .generation
      (Fvapi.Store.generationValue founder state layout previous now)) :
    (∃ head ∈ [layout.authority, layout.requests, layout.answers, layout.changes],
      ∃ d, head.root = some d ∧ c = .record d.ref.erase) ∨
    ∃ kind r, (layout.views.get kind).checkpoint = some r ∧ c = .record r := by
  unfold Fvapi.Store.generationValue at inside
  obtain ⟨ms, shape, perm, -, -⟩ := FvapiProof.Json.object_law
    ([("caller_id", .str founder), ("store_id", .str state.store),
      ("number", .int state.generation), ("compatibility", Fvapi.Store.compatibility),
      ("last_operation", .int state.counters.operation),
      ("last_request", .int state.counters.request), ("last_answer", .int state.counters.answer),
      ("last_change_seq", .int state.counters.change),
      ("catalog_revision", .int state.counters.catalog),
      ("authority", headValue layout.authority), ("requests", headValue layout.requests),
      ("answers", headValue layout.answers), ("changes", headValue layout.changes),
      ("views", .object (indexKinds.map fun kind =>
        (indexName kind, Fvapi.Store.viewValue (layout.views.get kind)))),
      ("created_ms", .int now)] ++ optionalValue "previous" refValue previous)
  rw [shape] at inside
  simp only [payloadEdges, ↓reduceIte] at inside
  obtain ⟨kv, held, found⟩ := refs_members inside
  obtain ⟨held, named⟩ := List.mem_filter.mp held
  have fieldIn := perm.mem_iff.mp held
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at fieldIn
  rcases fieldIn with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl) | previousIn
  · simp at found
  · simp at found
  · simp at found
  · unfold Fvapi.Store.compatibility at found
    obtain ⟨kv, held, found⟩ := refs_fields (by simp) found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [p_references_arr, referencesList] at found
  · simp at found
  · simp at found
  · simp at found
  · simp at found
  · simp at found
  · obtain ⟨d, rootIs, same⟩ := refs_head found
    exact .inl ⟨_, by simp, d, rootIs, same⟩
  · obtain ⟨d, rootIs, same⟩ := refs_head found
    exact .inl ⟨layout.requests, by simp, d, rootIs, same⟩
  · obtain ⟨d, rootIs, same⟩ := refs_head found
    exact .inl ⟨layout.answers, by simp, d, rootIs, same⟩
  · obtain ⟨d, rootIs, same⟩ := refs_head found
    exact .inl ⟨layout.changes, by simp, d, rootIs, same⟩
  · obtain ⟨kv, held, found⟩ := refs_fields (by
      intro kv inside
      obtain ⟨kind, _, rfl⟩ := List.mem_map.mp inside
      cases kind <;> simp [indexName]) found
    obtain ⟨kind, _, rfl⟩ := List.mem_map.mp held
    obtain ⟨r, checkpointIs, same⟩ := refs_view found
    exact .inr ⟨kind, r, checkpointIs, same⟩
  · simp at found
  · simp only [optionalValue, List.mem_map] at previousIn
    obtain ⟨_, _, rfl⟩ := previousIn
    simp at named

end Edges

end FvapiProof.Store.WriterSound
