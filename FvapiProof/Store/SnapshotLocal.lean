import FvapiSpec.Store.Graph

/-! Representation locality: worlds that agree on every object reachable from the generation
root carry the same reviewed representation. Snapshot acquisition reads only that closure, so a
snapshot world's unreachable objects never change what it denotes. -/
namespace FvapiProof.Store.SnapshotLocal

open FvapiSpec.Store Fvapi.Json

/-- Byte + decoded-record agreement on a set of object references. -/
structure Agree (w₁ w₂ : World) (R : ObjectRef → Prop) : Prop where
  bytes : ∀ ref, R ref → w₁.bytes ref = w₂.bytes ref
  records : ∀ r, R (.record r) → w₁.records r = w₂.records r

section Reach

variable {w₁ w₂ : World} {roots : List ObjectRef}

theorem reach_forward (agree : Agree w₁ w₂ (Reachable w₁ roots)) {ref : ObjectRef}
    (reached : Reachable w₁ roots ref) : Reachable w₂ roots ref := by
  induction reached with
  | root member => exact .root member
  | @child parent child parentReached edge ih =>
    obtain ⟨r, p, parentAt, found, member⟩ := edge
    subst parentAt
    refine .child ih ⟨r, p, rfl, ?_, member⟩
    rw [← agree.records r parentReached]
    exact found

theorem reach_backward (agree : Agree w₁ w₂ (Reachable w₁ roots)) {ref : ObjectRef}
    (reached : Reachable w₂ roots ref) : Reachable w₁ roots ref := by
  induction reached with
  | root member => exact .root member
  | @child parent child _ edge ih =>
    obtain ⟨r, p, parentAt, found, member⟩ := edge
    subst parentAt
    refine .child ih ⟨r, p, rfl, ?_, member⟩
    rw [agree.records r ih]
    exact found

theorem agree_symm (agree : Agree w₁ w₂ (Reachable w₁ roots)) :
    Agree w₂ w₁ (Reachable w₂ roots) :=
  ⟨fun ref reached => (agree.bytes ref (reach_backward agree reached)).symm,
   fun r reached => (agree.records r (reach_backward agree reached)).symm⟩

theorem stored_transfer {hash : Hash} {R : ObjectRef → Prop} (agree : Agree w₁ w₂ R)
    {ref : ObjectRef} (inside : R ref) (stored : Stored hash w₁ ref) : Stored hash w₂ ref := by
  obtain ⟨valid, bytes, found, length, digest, rest⟩ := stored
  refine ⟨valid, bytes, ?_, length, digest, ?_⟩
  · rw [← agree.bytes ref inside]
    exact found
  · cases ref with
    | blob _ => trivial
    | record r =>
      obtain ⟨p, present, encoding⟩ := rest
      exact ⟨p, by rw [← agree.records r inside]; exact present, encoding⟩

theorem closure_transfer {hash : Hash} (agree : Agree w₁ w₂ (Reachable w₁ roots))
    (closure : ClosureValid hash w₁ roots) : ClosureValid hash w₂ roots := by
  obtain ⟨list, nodup, members, stored, rank, ranked⟩ := closure
  refine ⟨list, nodup, fun ref => ?_, fun ref inside => ?_, rank, ?_⟩
  · rw [members ref]
    exact ⟨reach_forward agree, reach_backward agree⟩
  · exact stored_transfer agree ((members ref).mp inside) (stored ref inside)
  · intro parent inside child edge
    obtain ⟨r, p, parentAt, found, member⟩ := edge
    subst parentAt
    refine ranked _ inside child ⟨r, p, rfl, ?_, member⟩
    rw [agree.records r ((members _).mp inside)]
    exact found

end Reach

section Refs

theorem references_obj {fields : List (String × Value)}
    (plain : objectRefOf (.obj fields) = none) :
    references (.obj fields) = referencesMembers fields := by
  unfold references
  simp only [plain]

theorem references_arr (xs : List Value) : references (.arr xs) = referencesList xs := by
  unfold references
  rfl

theorem references_null : references .null = [] := by
  unfold references
  rfl

theorem references_ref {v : Value} {x : ObjectRef} (shape : objectRefOf v = some x) :
    references v = [x] := by
  unfold references
  simp only [shape]

theorem members_sub {fields : List (String × Value)} {name : String} {c : Value}
    (inside : (name, c) ∈ fields) : ∀ x ∈ references c, x ∈ referencesMembers fields := by
  induction fields with
  | nil => cases inside
  | cons head rest ih =>
    intro x found
    obtain ⟨key, value⟩ := head
    simp only [referencesMembers, List.mem_append]
    rcases List.mem_cons.mp inside with same | later
    · cases same
      exact Or.inl found
    · exact Or.inr (ih later x found)

theorem list_sub {xs : List Value} {c : Value} (inside : c ∈ xs) :
    ∀ x ∈ references c, x ∈ referencesList xs := by
  induction xs with
  | nil => cases inside
  | cons head rest ih =>
    intro x found
    simp only [referencesList, List.mem_append]
    rcases List.mem_cons.mp inside with same | later
    · subst same
      exact Or.inl found
    · exact Or.inr (ih later x found)

theorem key_unique {α : Type} : ∀ {l : List (String × α)} {a b : String × α},
    (l.map Prod.fst).Nodup → a ∈ l → b ∈ l → a.1 = b.1 → a = b
  | [], _, _, _, inside, _, _ => by cases inside
  | head :: rest, a, b, unique, aIn, bIn, same => by
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp aIn with rfl | aRest <;> rcases List.mem_cons.mp bIn with rfl | bRest
    · rfl
    · exact absurd (same ▸ List.mem_map_of_mem (f := Prod.fst) bRest) unique.1
    · exact absurd (same.symm ▸ List.mem_map_of_mem (f := Prod.fst) aRest) unique.1
    · exact key_unique unique.2 aRest bRest same

theorem member_json {fields : List (String × Value)} (unique : (fields.map Prod.fst).Nodup)
    {name : String} {c : Value} (inside : (name, c) ∈ fields) :
    member (jsonObject fields) name = some c := by
  have sorted := List.mergeSort_perm fields (fun a b => decide (a.1 ≤ b.1))
  simp only [jsonObject, member]
  cases located : (fields.mergeSort fun a b => decide (a.1 ≤ b.1)).find?
      (fun kv => kv.1 == name) with
  | none =>
    have missing := List.find?_eq_none.mp located (name, c) (sorted.symm.subset inside)
    simp at missing
  | some kv =>
    have kvIn := sorted.subset (List.mem_of_find?_eq_some located)
    have kvName : kv.1 = name := by simpa using List.find?_some located
    have same : kv = (name, c) := key_unique unique kvIn inside kvName
    simp [same]

theorem json_plain {fields : List (String × Value)} (noHash : "sha256" ∉ fields.map Prod.fst) :
    objectRefOf (jsonObject fields) = none := by
  have absent : member (jsonObject fields) "sha256" = none := by
    simp only [jsonObject, member, Option.map_eq_none_iff, List.find?_eq_none]
    intro kv inside same
    have named : kv.1 = "sha256" := by simpa using same
    have original := (List.mergeSort_perm fields _).subset inside
    exact noHash (named ▸ List.mem_map_of_mem (f := Prod.fst) original)
  simp only [objectRefOf, absent]

theorem json_mem {fields : List (String × Value)} {kv : String × Value} (inside : kv ∈ fields) :
    kv ∈ fields.mergeSort (fun a b => decide (a.1 ≤ b.1)) :=
  (List.mergeSort_perm fields _).symm.subset inside

theorem kind_of_name (kind : Kind) : kindOfName (kindName kind) = some kind := by
  cases kind <;> rfl

theorem object_ref_value (r : AnyRecordRef) : objectRefOf (refValue r) = some (.record r) := by
  have unique : (([("kind", Value.str (kindName r.kind)), ("sha256", .str r.digest.hex),
      ("bytes", .int r.bytes)] : List (String × Value)).map Prod.fst).Nodup := by
    show (["kind", "sha256", "bytes"] : List String).Nodup
    decide
  have hashAt := member_json unique (name := "sha256") (List.mem_cons_of_mem _
    (List.mem_cons_self ..))
  have sizeAt := member_json unique (name := "bytes") (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have kindAt := member_json unique (name := "kind") (List.mem_cons_self ..)
  unfold refValue
  simp only [objectRefOf, hashAt, sizeAt, kindAt, kind_of_name, Option.map_some]
  cases r
  rfl

end Refs

section Within

/-- Every reference nested in `v` (as `references` collects them) is reachable. -/
def Within (w : World) (roots : List ObjectRef) (v : Value) : Prop :=
  ∀ x ∈ references v, Reachable w roots x

variable {w : World} {roots : List ObjectRef}

theorem within_obj {fields : List (String × Value)} (within : Within w roots (.obj fields))
    (plain : objectRefOf (.obj fields) = none) {name : String} {c : Value}
    (inside : (name, c) ∈ fields) : Within w roots c := fun x found =>
  within x (by rw [references_obj plain]; exact members_sub inside x found)

theorem within_json {fields : List (String × Value)} (within : Within w roots (jsonObject fields))
    (noHash : "sha256" ∉ fields.map Prod.fst) {name : String} {c : Value}
    (inside : (name, c) ∈ fields) : Within w roots c :=
  within_obj within (json_plain noHash) (json_mem inside)

theorem within_member {v c : Value} {name : String} (within : Within w roots v)
    (plain : objectRefOf v = none) (found : member v name = some c) : Within w roots c := by
  cases v with
  | obj fields =>
    simp only [member, Option.map_eq_some_iff] at found
    obtain ⟨kv, located, rfl⟩ := found
    exact within_obj within plain (name := kv.1) (by simpa using List.mem_of_find?_eq_some located)
  | _ => simp [member] at found

theorem within_null : Within w roots .null := by
  intro x inside
  rw [references_null] at inside
  cases inside

theorem within_field {v : Value} {name : String} (within : Within w roots v)
    (plain : objectRefOf v = none) : Within w roots (field v name) := by
  unfold field
  cases found : member v name with
  | none => exact within_null
  | some c => exact within_member within plain found

theorem within_elem {xs : List Value} {c : Value} (within : Within w roots (.arr xs))
    (inside : c ∈ xs) : Within w roots c := fun x found =>
  within x (by rw [references_arr]; exact list_sub inside x found)

theorem within_array {v c : Value} {name : String} (within : Within w roots v)
    (plain : objectRefOf v = none) (inside : c ∈ arrayAt v name) : Within w roots c := by
  unfold arrayAt at inside
  cases found : member v name with
  | none => simp [found] at inside
  | some child =>
    rw [found] at inside
    cases child with
    | arr xs => exact within_elem (within_member within plain found) inside
    | _ => cases inside

theorem within_ref {v : Value} {x : ObjectRef} (within : Within w roots v)
    (shape : objectRefOf v = some x) : Reachable w roots x :=
  within x (by rw [references_ref shape]; exact List.mem_singleton_self x)

theorem within_ref_value {r : AnyRecordRef} (within : Within w roots (refValue r)) :
    Reachable w roots (.record r) :=
  within_ref within (object_ref_value r)

theorem within_record_at {v p : Value} (within : Within w roots v)
    (found : w.recordAt v = some p) :
    ∃ r, objectRefOf v = some (.record r) ∧ Reachable w roots (.record r) ∧
      w.records r = some p := by
  unfold World.recordAt at found
  cases shape : objectRefOf v with
  | none => simp [shape] at found
  | some ref =>
    cases ref with
    | blob _ => simp [shape] at found
    | record r =>
      simp only [shape] at found
      exact ⟨r, rfl, within_ref within shape, found⟩

/-- A reachable record's payload members other than generation provenance are edges. -/
theorem within_payload_field {r : AnyRecordRef} {p : Value} {name : String}
    (reached : Reachable w roots (.record r)) (found : w.records r = some p)
    (plain : objectRefOf p = none) (named : name ≠ "previous") :
    Within w roots (field p name) := by
  unfold field
  cases located : member p name with
  | none => exact within_null
  | some c =>
    intro x inside
    refine .child reached ⟨r, p, rfl, found, ?_⟩
    cases p with
    | obj fields =>
      simp only [member, Option.map_eq_some_iff] at located
      obtain ⟨kv, kvAt, rfl⟩ := located
      have kvIn := List.mem_of_find?_eq_some kvAt
      have kvName : kv.1 = name := by simpa using List.find?_some kvAt
      unfold payloadEdges
      split
      · refine members_sub (name := kv.1) (List.mem_filter.mpr ⟨by simpa using kvIn, ?_⟩) x
          inside
        simp [kvName, named]
      · rw [references_obj plain]
        exact members_sub (name := kv.1) (by simpa using kvIn) x inside
    | _ => simp [member] at located

end Within

section Schema

theorem record_plain {fields : List Field} {v : Value} (shape : Denotes (.record fields) v)
    (noHash : "sha256" ∉ fields.map Prod.fst) : objectRefOf v = none := by
  cases v with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj ms =>
    obtain ⟨_, keys, _⟩ := shape
    have absent : member (.obj ms) "sha256" = none := by
      simp only [member, Option.map_eq_none_iff, List.find?_eq_none]
      intro kv inside same
      have named : kv.1 = "sha256" := by simpa using same
      exact noHash (named ▸ keys kv inside)
    simp only [objectRefOf, absent]

/-- A record schema's listed field, at any position, required or optional. -/
theorem field_denotes {fields : List Field} {v : Value} {name : String} {needed : Bool}
    {schema : Schema} (shape : Denotes (.record fields) v)
    (included : (name, needed, schema) ∈ fields) {c : Value} (found : member v name = some c) :
    Denotes schema c := by
  cases v with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj ms =>
    have listed := shape.2.2
    clear shape
    induction fields with
    | nil => cases included
    | cons head rest ih =>
      simp only [FieldsDenote] at listed
      rcases List.mem_cons.mp included with same | later
      · subst same
        simpa only [found] using listed.1
      · exact ih later listed.2

theorem field_plain {fields : List Field} {v : Value} {name : String} {needed : Bool}
    {inner : List Field} (shape : Denotes (.record fields) v)
    (included : (name, needed, .record inner) ∈ fields)
    (noHash : "sha256" ∉ inner.map Prod.fst) : objectRefOf (field v name) = none := by
  unfold field
  cases found : member v name with
  | none => rfl
  | some c => exact record_plain (field_denotes shape included found) noHash

theorem payload_plain {kind : Kind} {p : Value} (admissible : PayloadAdmissible kind p) :
    objectRefOf p = none := by
  have shape := admissible.1
  cases kind
  all_goals first
    | exact record_plain shape (by decide)
    | skip
  simp only [payloadSchema, chunkPayload, indexNames, List.map, Denotes, BranchDenotes] at shape
  rcases shape with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact record_plain h (by decide)
    | cases h

end Schema

section Directory

variable {w w₁ w₂ : World} {roots : List ObjectRef} {hash : Hash}

theorem agree_refl {R : ObjectRef → Prop} : Agree w w R := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem admissible_of_reached (closure : ClosureValid hash w roots) {r : AnyRecordRef}
    {p : Value} (reached : Reachable w roots (.record r)) (found : w.records r = some p) :
    PayloadAdmissible r.kind p := by
  obtain ⟨_, _, members, stored, _⟩ := closure
  obtain ⟨_, bytes, _, _, _, p', present, encoding⟩ := stored _ ((members _).mpr reached)
  rw [found] at present
  cases present
  obtain ⟨_, _, _, _, admissible⟩ := encoding
  exact admissible

theorem reached_plain (closure : ClosureValid hash w roots) {r : AnyRecordRef} {p : Value}
    (reached : Reachable w roots (.record r)) (found : w.records r = some p) :
    objectRefOf p = none :=
  payload_plain (admissible_of_reached closure reached found)

theorem within_payload_array {r : AnyRecordRef} {p c : Value} {name : String}
    (reached : Reachable w roots (.record r)) (found : w.records r = some p)
    (plain : objectRefOf p = none) (named : name ≠ "previous") (inside : c ∈ arrayAt p name) :
    Within w roots c := by
  have whole := within_payload_field (name := name) reached found plain named
  unfold arrayAt at inside
  unfold field at whole
  cases located : member p name with
  | none => simp [located] at inside
  | some child =>
    rw [located] at inside whole
    cases child with
    | arr xs => exact within_elem whole inside
    | _ => cases inside

theorem edge_reach {range : Range} {blocks : Nat} {ref : AnyRecordRef}
    (within : Within w roots (edgeValue range blocks ref)) : Reachable w roots (.record ref) := by
  unfold edgeValue at within
  refine within_ref_value (within_json within ?_ (name := "object") ?_)
  · show "sha256" ∉ (["first", "last", "count", "blocks", "object"] : List String)
    decide
  · simp

theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (same : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rw [same a (List.mem_cons_self ..), ih (fun b inside => same b (List.mem_cons_of_mem _ inside))]

/-- A stored directory under a reachable root: every node + block is reachable, and the same
directory is stored in any world agreeing on the reachable set. -/
theorem directory_transfer (agree : Agree w₁ w₂ (Reachable w₁ roots))
    (closure : ClosureValid hash w₁ roots) {d : Directory} (stored : StoredDirectory w₁ d)
    (top : Reachable w₁ roots (.record d.ref.erase)) :
    StoredDirectory w₂ d ∧ ∀ block ∈ d.flatten, Reachable w₁ roots (.record block.ref) := by
  induction stored with
  | @leaf ref stream range blocks p found shape present =>
    have topAt : Reachable w₁ roots (.record ref.erase) := top
    have plain := reached_plain closure topAt found
    have blockReach : ∀ block ∈ blocks, Reachable w₁ roots (.record block.ref) := by
      intro block inside
      have edgeIn : edgeValue block.range 1 block.ref ∈ arrayAt p "children" := by
        rw [shape.2.2.2.2.2.2]
        simp only [Directory.childrenValue]
        exact List.mem_map_of_mem inside
      exact edge_reach (within_payload_array topAt found plain (by decide) edgeIn)
    refine ⟨.leaf (by rw [← agree.records _ topAt]; exact found) shape
      (fun block inside => ?_), ?_⟩
    · obtain ⟨contents, present, rest⟩ := present block inside
      exact ⟨contents, by rw [← agree.records _ (blockReach block inside)]; exact present, rest⟩
    · intro block inside
      simp only [Directory.flatten] at inside
      exact blockReach block inside
  | @branch ref stream range level blocks children p found shape _ ih =>
    have topAt : Reachable w₁ roots (.record ref.erase) := top
    have plain := reached_plain closure topAt found
    have childReach : ∀ child ∈ children, Reachable w₁ roots (.record child.ref.erase) := by
      intro child inside
      have edgeIn : edgeValue child.range child.blocks child.ref.erase ∈
          arrayAt p "children" := by
        rw [shape.2.2.2.2.2.2]
        simp only [Directory.childrenValue]
        exact List.mem_map_of_mem inside
      exact edge_reach (within_payload_array topAt found plain (by decide) edgeIn)
    refine ⟨.branch (by rw [← agree.records _ topAt]; exact found) shape
      (fun child inside => (ih child inside (childReach child inside)).1), ?_⟩
    intro block inside
    simp only [Directory.flatten, List.mem_flatMap] at inside
    obtain ⟨child, childIn, blockIn⟩ := inside
    exact (ih child childIn (childReach child childIn)).2 block blockIn

theorem history_root {head : Value} {stream : Stream} {items : List Value}
    {d : Directory} (within : Within w roots head) (plain : objectRefOf head = none)
    (directory : HistoryDirectory w head stream items d) :
    Reachable w roots (.record d.ref.erase) := by
  have rootWithin := within_field (name := "root") within plain
  rw [directory.2.2.2.1] at rootWithin
  exact within_ref_value rootWithin

theorem history_transfer (agree : Agree w₁ w₂ (Reachable w₁ roots))
    (closure : ClosureValid hash w₁ roots) {s : State} {head : Value} {stream : Stream}
    {items : List Value} (within : Within w₁ roots head) (plain : objectRefOf head = none)
    (history : HistoryAt s w₁ head stream items) : HistoryAt s w₂ head stream items := by
  rcases history with empty | ⟨d, directory, generations⟩
  · exact .inl empty
  · have top := history_root within plain directory
    obtain ⟨rootValid, streamAt, stored, rootAt, level, count, blocks, itemsAt⟩ := directory
    obtain ⟨stored₂, blockReach⟩ := directory_transfer agree closure stored top
    have blockSame : ∀ block ∈ d.flatten, w₁.records block.ref = w₂.records block.ref :=
      fun block inside => agree.records _ (blockReach block inside)
    refine .inr ⟨d, ⟨rootValid, streamAt, stored₂, rootAt, level, count, blocks, ?_⟩, ?_⟩
    · rw [itemsAt]
      apply flatMap_congr
      intro block inside
      simp only [blockItems, blockSame block inside]
    · refine ⟨generations.1, fun block inside => ?_⟩
      have generation := generations.2 block inside
      unfold BlockGeneration at generation ⊢
      rw [← blockSame block inside]
      exact generation

theorem history_items_within (closure : ClosureValid hash w roots) {s : State} {head : Value}
    {stream : Stream} {items : List Value} (within : Within w roots head)
    (plain : objectRefOf head = none) (history : HistoryAt s w head stream items) :
    ∀ item ∈ items, Within w roots item := by
  rcases history with ⟨_, _, rfl⟩ | ⟨d, directory, _⟩
  · intro item inside
    cases inside
  · have top := history_root within plain directory
    obtain ⟨_, _, stored, _, _, _, _, itemsAt⟩ := directory
    have blockReach := (directory_transfer agree_refl closure stored top).2
    intro item inside
    rw [itemsAt] at inside
    simp only [List.mem_flatMap] at inside
    obtain ⟨block, blockIn, itemIn⟩ := inside
    unfold blockItems at itemIn
    cases found : w.records block.ref with
    | none => simp [found] at itemIn
    | some segment =>
      simp only [found, Option.map_some, Option.getD_some] at itemIn
      have reached := blockReach block blockIn
      exact within_payload_array reached found (reached_plain closure reached found) (by decide)
        itemIn

end Directory

section Roots

variable {w : World} {roots : List ObjectRef}

theorem root_member_ne (ref : LogicalRef) : rootMember ref ≠ "sha256" := by
  cases ref <;> simp [rootMember]

theorem event_reach {A : AddressMap} {e : Event} (within : Within w roots (eventValue A e))
    {logical : LogicalRef} (inside : logical ∈ e.roots) :
    Reachable w roots (.record (A logical)) := by
  unfold eventValue at within
  refine within_ref_value (within_json within ?_ (name := rootMember logical) ?_)
  · simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, List.mem_append,
      List.mem_cons, List.mem_map, Function.comp_def, List.not_mem_nil, not_or]
    refine ⟨by decide, ?_⟩
    rintro ⟨ref, _, named⟩
    exact root_member_ne ref named
  · exact List.mem_append_right _ (List.mem_map_of_mem (f := fun ref =>
      (rootMember ref, refValue (A ref))) inside)

/-- Generation member `name` (other than provenance), denoting a head. -/
theorem generation_head {hash : Hash} {root : RecordRef .generation} {generation : Value}
    (closure : ClosureValid hash w [.record root.erase])
    (found : w.records root.erase = some generation) {name : String} (named : name ≠ "previous")
    (included : (name, true, headSchema) ∈
      (match payloadSchema .generation with | .record fields => fields | _ => [])) :
    Within w [.record root.erase] (field generation name) ∧
      objectRefOf (field generation name) = none := by
  have reached : Reachable w [.record root.erase] (.record root.erase) :=
    .root (List.mem_singleton_self _)
  have admissible := admissible_of_reached closure reached found
  refine ⟨within_payload_field reached found (payload_plain admissible) named, ?_⟩
  exact field_plain (fields := match payloadSchema .generation with
    | .record fields => fields | _ => []) admissible.1 included (by decide)

theorem roots_reachable {hash : Hash} {limits : Limits} {s : State} {A : AddressMap}
    {root : RecordRef .generation} (rep : Representation hash limits s A w root) :
    ∀ logical ∈ s.authority.flatMap Event.roots,
      Reachable w [.record root.erase] (.record (A logical)) := by
  obtain ⟨_, _, _, _, closure, _, _, generation, found, _, _, _, _, _, _, _, _, _, authority,
    _⟩ := rep
  obtain ⟨headWithin, headPlain⟩ := generation_head closure
    found (name := "authority") (by decide) (List.mem_of_getElem? (i := 10) rfl)
  have items := history_items_within closure headWithin headPlain authority
  intro logical inside
  simp only [List.mem_flatMap] at inside
  obtain ⟨e, eIn, logicalIn⟩ := inside
  exact event_reach (items _ (List.mem_map_of_mem eIn)) logicalIn

end Roots

section Transfer

variable {w₁ w₂ : World} {roots : List ObjectRef} {hash : Hash}

theorem required_present {fields : List Field} {v : Value} {name : String} {schema : Schema}
    (shape : Denotes (.record fields) v) (included : (name, true, schema) ∈ fields) :
    ∃ c, member v name = some c ∧ Denotes schema c := by
  cases v with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj ms =>
    have listed := shape.2.2
    clear shape
    induction fields with
    | nil => cases included
    | cons head rest ih =>
      simp only [FieldsDenote] at listed
      rcases List.mem_cons.mp included with same | later
      · subst same
        cases found : member (.obj ms) name with
        | none =>
          simp only [found] at listed
          exact absurd listed.1 (by decide)
        | some c => exact ⟨c, rfl, by simpa only [found] using listed.1⟩
      · exact ih later listed.2

theorem nested_plain {fields inner innermost : List Field} {v : Value} {outer name : String}
    {needed needed' : Bool} (shape : Denotes (.record fields) v)
    (included : (outer, needed, .record inner) ∈ fields)
    (included' : (name, needed', .record innermost) ∈ inner)
    (noHash : "sha256" ∉ innermost.map Prod.fst) :
    objectRefOf (field (field v outer) name) = none := by
  unfold field
  cases found : member v outer with
  | none => rfl
  | some c => exact field_plain (field_denotes shape included found) included' noHash

/-- A value denoting a `k` reference names a `k` record. -/
theorem ref_kind {k : Kind} {v : Value} {r : AnyRecordRef} (shape : Denotes (refSchema k) v)
    (located : objectRefOf v = some (.record r)) : r.kind = k := by
  obtain ⟨tag, tagAt, tagShape⟩ := required_present shape (name := "kind") (List.mem_cons_self ..)
  obtain ⟨digest, digestAt, digestShape⟩ := required_present shape (name := "sha256")
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨size, sizeAt, sizeShape⟩ := required_present shape (name := "bytes")
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  cases tag <;> simp only [literal, atom, Denotes, ScalarDenotes] at tagShape
  cases digest <;> simp only [atom, Denotes, ScalarDenotes] at digestShape
  cases size <;> simp only [atom, Denotes, ScalarDenotes] at sizeShape
  rename_i t h n
  subst tagShape
  simp only [objectRefOf, digestAt, sizeAt, tagAt, kind_of_name, Option.map_some,
    Option.some.injEq, ObjectRef.record.injEq] at located
  rw [← located]

theorem audit_content (contentRef : AnyRecordRef) (a : Audit) :
    field (auditValue contentRef a) "content" = refValue contentRef := by
  unfold field auditValue
  rw [member_json (name := "content") (c := refValue contentRef) (by
    show (["caller_id", "principal", "credential_id", "scope", "policy", "route",
      "received_ms", "status", "outcome", "retention", "content"] : List String).Nodup
    decide) (by simp)]
  rfl

theorem related_mono {α β : Type} {R S : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, (∀ a ∈ as, ∀ b, R a b → S a b) →
      RelatedLists R as bs → RelatedLists S as bs
  | [], [], _, _ => trivial
  | a :: _, b :: _, step, related =>
    ⟨step a (List.mem_cons_self ..) b related.1,
      related_mono (fun a' inside b' => step a' (List.mem_cons_of_mem _ inside) b') related.2⟩
  | [], _ :: _, _, related => related.elim
  | _ :: _, [], _, related => related.elim

theorem member_within {w : World} {v c : Value} {name : String}
    (within : Within w roots (field v name)) (found : member v name = some c) :
    Within w roots c := by
  unfold field at within
  rw [found] at within
  exact within

theorem record_at_transfer (agree : Agree w₁ w₂ (Reachable w₁ roots)) {v p : Value}
    (within : Within w₁ roots v) (found : w₁.recordAt v = some p) : w₂.recordAt v = some p := by
  obtain ⟨r, shape, reached, present⟩ := within_record_at within found
  simp only [World.recordAt, shape]
  rw [← agree.records r reached]
  exact present

theorem record_at_back (agree : Agree w₁ w₂ (Reachable w₁ roots)) {v p : Value}
    (within : Within w₁ roots v) (found : w₂.recordAt v = some p) : w₁.recordAt v = some p := by
  unfold World.recordAt at found ⊢
  cases shape : objectRefOf v with
  | none => simp [shape] at found
  | some ref =>
    cases ref with
    | blob _ => simp [shape] at found
    | record r =>
      simp only [shape] at found ⊢
      rw [agree.records r (within_ref within shape)]
      exact found

theorem canonical_transfer (agree : Agree w₁ w₂ (Reachable w₁ roots)) {reference value : Value}
    (within : Within w₁ roots reference) (canonical : CanonicalBlobValue w₁ reference value) :
    CanonicalBlobValue w₂ reference value := by
  obtain ⟨ref, bytes, shape, present, rest⟩ := canonical
  exact ⟨ref, bytes, shape, by rw [← agree.bytes _ (within_ref within shape)]; exact present,
    rest⟩

theorem profile_transfer (agree : Agree w₁ w₂ (Reachable w₁ roots)) {descriptor raw : Value}
    (admissible : PayloadAdmissible .verificationProfile descriptor)
    (fields : ∀ name, name ≠ "previous" → Within w₁ roots (field descriptor name))
    (profile : ProfileBytes hash w₁ descriptor raw) : ProfileBytes hash w₂ descriptor raw := by
  obtain ⟨ref, bytes, members, shape, present, outcome, rawAt, version, ident, profileId,
    execution, targets, executionBlob, executionShape, targetsBlob, targetsShape,
    identities⟩ := profile
  have blobWithin : Within w₁ roots (field (field descriptor "profile") "blob") :=
    within_field (fields "profile" (by decide))
      (field_plain admissible.1 (List.mem_of_getElem? (i := 2) rfl) (by decide))
  have executionWithin : Within w₁ roots (field (field descriptor "execution") "blob") :=
    within_field (fields "execution" (by decide))
      (field_plain admissible.1 (List.mem_of_getElem? (i := 3) rfl) (by decide))
  have targetsWithin :
      Within w₁ roots (field (field (field descriptor "comparator") "targets") "blob") :=
    within_field (within_field (fields "comparator" (by decide))
      (field_plain admissible.1 (List.mem_of_getElem? (i := 5) rfl) (by decide)))
      (nested_plain admissible.1 (List.mem_of_getElem? (i := 5) rfl)
        (List.mem_of_getElem? (i := 3) rfl) (by decide))
  exact ⟨ref, bytes, members, shape,
    by rw [← agree.bytes _ (within_ref blobWithin shape)]; exact present, outcome, rawAt,
    version, ident, profileId, execution, targets,
    canonical_transfer agree executionWithin executionBlob, executionShape,
    canonical_transfer agree targetsWithin targetsBlob, targetsShape, identities⟩

theorem meaning_transfer (agree : Agree w₁ w₂ (Reachable w₁ roots))
    (closure : ClosureValid hash w₁ roots) {s : State} {A : AddressMap} {logical : LogicalRef}
    {ref : AnyRecordRef} {p : Value} (reached : Reachable w₁ roots (.record ref))
    (means : Meaning s A w₁ logical ref p) : Meaning s A w₂ logical ref p := by
  obtain ⟨refAt, present, rest⟩ := means
  have plain := reached_plain closure reached present
  refine ⟨refAt, by rw [← agree.records _ reached]; exact present, ?_⟩
  cases logical with
  | row caller id rev =>
    obtain ⟨kindAt, r, rIn, callerAt, idAt, revAt, pAt, items, history, related⟩ := rest
    have admissible := admissible_of_reached closure reached present
    rw [kindAt] at admissible
    have headWithin := within_payload_field reached present plain (name := "attempts")
      (by decide)
    have headPlain : objectRefOf (field p "attempts") = none :=
      field_plain admissible.1 (List.mem_of_getElem? (i := 7) rfl) (by decide)
    have itemsWithin := history_items_within closure headWithin headPlain history
    refine ⟨kindAt, r, rIn, callerAt, idAt, revAt, pAt, items,
      history_transfer agree closure headWithin headPlain history, ?_⟩
    exact related_mono (fun item itemIn _ ⟨stored, storedAt, same⟩ =>
      ⟨stored, record_at_transfer agree (itemsWithin item itemIn) storedAt, same⟩) related
  | audit ordinal =>
    obtain ⟨kindAt, a, aIn, ordinalAt, contentRef, contentKind, contentPresent, pAt⟩ := rest
    have contentWithin := within_payload_field reached present plain (name := "content")
      (by decide)
    rw [pAt, audit_content] at contentWithin
    exact ⟨kindAt, a, aIn, ordinalAt, contentRef, contentKind,
      by rw [← agree.records _ (within_ref_value contentWithin)]; exact contentPresent, pAt⟩
  | entry _ => exact rest
  | origin _ _ => exact rest
  | answer _ _ => exact rest
  | admission _ => exact rest
  | delivery _ => exact rest
  | descriptor _ => exact rest

theorem cross_transfer (agree : Agree w₁ w₂ (Reachable w₁ roots))
    (closure : ClosureValid hash w₁ roots) {s : State} {r : AnyRecordRef} {p : Value}
    (reached : Reachable w₁ roots (.record r)) (found : w₁.records r = some p)
    (cross : CrossRecord hash s w₁ r.kind p) : CrossRecord hash s w₂ r.kind p := by
  have admissible := admissible_of_reached closure reached found
  have plain := payload_plain admissible
  have fields : ∀ name, name ≠ "previous" → Within w₁ roots (field p name) :=
    fun name named => within_payload_field reached found plain named
  have moved : ∀ name, name ≠ "previous" → ∀ q, w₁.recordAt (field p name) = some q →
      w₂.recordAt (field p name) = some q :=
    fun name named _ located => record_at_transfer agree (fields name named) located
  generalize r.kind = kind at admissible cross ⊢
  cases kind with
  | entryRevision =>
    obtain ⟨receipt, located, rest⟩ := cross
    exact ⟨receipt, moved "admission" (by decide) _ located, rest⟩
  | rowOrigin =>
    obtain ⟨audit, located, rest⟩ := cross
    exact ⟨audit, moved "request" (by decide) _ located, rest⟩
  | rowRevision =>
    obtain ⟨origin, located, idAt, callerAt, created, requestOrigin, resolvedPart⟩ := cross
    refine ⟨origin, moved "origin" (by decide) _ located, idAt, callerAt, created,
      requestOrigin, fun resolved inside => ?_⟩
    obtain ⟨audit, auditAt, rest⟩ := resolvedPart resolved inside
    have resolvedAt : member p "resolved" = some resolved := inside
    have resolvedWithin := member_within (fields "resolved" (by decide)) resolvedAt
    have resolvedPlain := record_plain
      (field_denotes admissible.1 (List.mem_of_getElem? (i := 6) rfl) resolvedAt) (by decide)
    exact ⟨audit, record_at_transfer agree (within_field resolvedWithin resolvedPlain) auditAt,
      rest⟩
  | requestRecord =>
    intro contentRef inside
    obtain ⟨content, contentAt, rest⟩ := cross contentRef inside
    have contentWithin := member_within (fields "content" (by decide)) (inside : _ = _)
    exact ⟨content, record_at_transfer agree contentWithin contentAt, rest⟩
  | answer =>
    obtain ⟨audit, auditAt, callerAt, routeAt, check⟩ := cross
    refine ⟨audit, moved "request" (by decide) _ auditAt, callerAt, routeAt, fun isCheck => ?_⟩
    obtain ⟨content, contentAt, body⟩ := check isCheck
    obtain ⟨auditRef, _, auditReached, auditPresent⟩ :=
      within_record_at (fields "request" (by decide)) auditAt
    have auditFields := within_payload_field auditReached auditPresent
      (reached_plain closure auditReached auditPresent) (name := "content") (by decide)
    exact ⟨content, record_at_transfer agree auditFields contentAt, body⟩
  | verificationProfile =>
    obtain ⟨raw, profile⟩ := cross
    exact ⟨raw, profile_transfer agree admissible fields profile⟩
  | evidence =>
    obtain ⟨profile, raw, challenge, profileAt, profileBytes, challengeAt, callerAt, kernels⟩ :=
      cross
    obtain ⟨profileRef, profileShape, profileReached, profilePresent⟩ :=
      within_record_at (fields "profile" (by decide)) profileAt
    have profileKind : profileRef.kind = .verificationProfile := by
      obtain ⟨profileValue, profileMember, profileDenotes⟩ := required_present
        (name := "profile") admissible.1 (List.mem_of_getElem? (i := 3) rfl)
      have same : field p "profile" = profileValue := by
        unfold field
        rw [profileMember]
        rfl
      rw [same] at profileShape
      exact ref_kind profileDenotes profileShape
    have profileAdmissible := admissible_of_reached closure profileReached profilePresent
    rw [profileKind] at profileAdmissible
    have profileFields : ∀ name, name ≠ "previous" → Within w₁ roots (field profile name) :=
      fun name named => within_payload_field profileReached profilePresent
        (payload_plain profileAdmissible) named
    exact ⟨profile, raw, challenge, moved "profile" (by decide) _ profileAt,
      profile_transfer agree profileAdmissible profileFields profileBytes,
      moved "challenge" (by decide) _ challengeAt, callerAt, kernels⟩
  | admissionReceipt =>
    obtain ⟨evidence, history, nonempty, related⟩ := cross
    have headWithin := fields "evidence" (by decide)
    have headPlain : objectRefOf (field p "evidence") = none :=
      field_plain admissible.1 (List.mem_of_getElem? (i := 5) rfl) (by decide)
    have itemsWithin := history_items_within closure headWithin headPlain history
    exact ⟨evidence, history_transfer agree closure headWithin headPlain history, nonempty,
      related_mono (fun item itemIn _ ⟨report, reportAt, rest⟩ =>
        ⟨report, record_at_transfer agree (itemsWithin item itemIn) reportAt, rest⟩) related⟩
  | deliveryReceipt =>
    obtain ⟨audit, auditAt, sameFields, answersPart, e, eIn, entryAt, termsAt, offered⟩ := cross
    have answerWithin : ∀ x, member p "answer" = some x → Within w₁ roots x :=
      fun _ located => member_within (fields "answer" (by decide)) located
    refine ⟨audit, moved "request" (by decide) _ auditAt, sameFields, fun ref inside => ?_, e,
      eIn, entryAt, termsAt, ?_⟩
    · obtain ⟨answer, answerAt, rest⟩ := answersPart ref inside
      exact ⟨answer, record_at_transfer agree (answerWithin ref inside) answerAt, rest⟩
    · rcases offered with
        ⟨offeredAt, uncertified⟩ | unnamed | ⟨answerRef, answer, located, answerAt, rest⟩
      · exact .inl ⟨offeredAt, fun answerRef inside answer answerAt =>
          uncertified answerRef inside answer
            (record_at_back agree (answerWithin answerRef inside) answerAt)⟩
      · exact .inr (.inl unnamed)
      · exact .inr (.inr ⟨answerRef, answer, located,
          record_at_transfer agree (answerWithin answerRef located) answerAt, rest⟩)
  | rowAttempt => exact cross
  | requestContent => exact cross
  | challenge => exact cross
  | segment => exact cross
  | historyNode => exact cross
  | indexChunk => exact cross
  | indexCheckpoint => exact cross
  | generation => exact cross

theorem view_transfer (agree : Agree w₁ w₂ (Reachable w₁ roots))
    (closure : ClosureValid hash w₁ roots) {limits : Limits} {s : State} {A : AddressMap}
    {kind : IndexKind} {view : Value} (within : Within w₁ roots view)
    (shape : Denotes viewSchema view) (represented : ViewRepresentation limits s A w₁ kind view) :
    ViewRepresentation limits s A w₂ kind view := by
  obtain ⟨covered, tailCount, tailBytes, countBound, bytesBound, checkpointPart⟩ := represented
  refine ⟨covered, tailCount, tailBytes, countBound, bytesBound, ?_⟩
  rcases checkpointPart with empty | ⟨checkpointRef, checkpoint, items, refAt, recordAt, indexAt,
    operationAt, authority, chunks, occupancy, exact⟩
  · exact .inl empty
  · have viewPlain : objectRefOf view = none := record_plain shape (by decide)
    have refWithin := within_member within viewPlain refAt
    obtain ⟨r, refShape, reached, present⟩ := within_record_at refWithin recordAt
    have kindAt := ref_kind (field_denotes shape (List.mem_cons_self ..) refAt) refShape
    have admissible := admissible_of_reached closure reached present
    rw [kindAt] at admissible
    have plain := payload_plain admissible
    have sourceWithin := within_payload_field reached present plain (name := "source")
      (by decide)
    have sourcePlain : objectRefOf (field checkpoint "source") = none :=
      field_plain admissible.1 (List.mem_of_getElem? (i := 2) rfl) (by decide)
    have authorityWithin := within_field (name := "authority") sourceWithin sourcePlain
    have authorityPlain : objectRefOf (field (field checkpoint "source") "authority") = none :=
      nested_plain admissible.1 (List.mem_of_getElem? (i := 2) rfl)
        (List.mem_of_getElem? (i := 1) rfl) (by decide)
    have chunksWithin := within_payload_field reached present plain (name := "chunks")
      (by decide)
    have chunksPlain : objectRefOf (field checkpoint "chunks") = none :=
      field_plain admissible.1 (List.mem_of_getElem? (i := 3) rfl) (by decide)
    refine .inr ⟨checkpointRef, checkpoint, items, refAt,
      record_at_transfer agree refWithin recordAt, indexAt, operationAt,
      history_transfer agree closure authorityWithin authorityPlain authority,
      history_transfer agree closure chunksWithin chunksPlain chunks, ?_, exact⟩
    intro directory valid stored₂ rootAt
    have top₁ : Reachable w₁ roots (.record directory.ref.erase) := by
      have rootWithin := within_field (name := "root") chunksWithin chunksPlain
      rw [rootAt] at rootWithin
      exact within_ref_value rootWithin
    obtain ⟨stored₁, -⟩ := directory_transfer (agree_symm agree)
      (closure_transfer agree closure) stored₂ (reach_forward agree top₁)
    exact occupancy directory valid stored₁ rootAt

/-- Locality: the reviewed representation depends on the world only through the objects
reachable from the generation root. -/
theorem representation_local {limits : Limits} {s : State} {A : AddressMap}
    {root : RecordRef .generation} (agree : Agree w₁ w₂ (Reachable w₁ [.record root.erase]))
    (rep : Representation hash limits s A w₁ root) : Representation hash limits s A w₂ root := by
  have reachRoots := roots_reachable rep
  obtain ⟨limitsValid, committed, replayed, delivery, closure, meaning, cross, generation, found,
    callers, founder, store, number, operation, request, answer, change, catalog, authority,
    requests, answers, changes, views⟩ := rep
  have rootReach : Reachable w₁ [.record root.erase] (.record root.erase) :=
    .root (List.mem_singleton_self _)
  obtain ⟨authorityWithin, authorityPlain⟩ := generation_head closure found
    (name := "authority") (by decide) (List.mem_of_getElem? (i := 10) rfl)
  obtain ⟨requestsWithin, requestsPlain⟩ := generation_head closure found
    (name := "requests") (by decide) (List.mem_of_getElem? (i := 11) rfl)
  obtain ⟨answersWithin, answersPlain⟩ := generation_head closure found
    (name := "answers") (by decide) (List.mem_of_getElem? (i := 12) rfl)
  obtain ⟨changesWithin, changesPlain⟩ := generation_head closure found
    (name := "changes") (by decide) (List.mem_of_getElem? (i := 13) rfl)
  have admissible := admissible_of_reached closure rootReach found
  have viewsWithin := within_payload_field rootReach found (payload_plain admissible)
    (name := "views") (by decide)
  obtain ⟨viewsValue, viewsAt, viewsShape⟩ := required_present (name := "views") admissible.1
    (List.mem_of_getElem? (i := 14) rfl)
  have viewsField : field generation "views" = viewsValue := by
    unfold field
    rw [viewsAt]
    rfl
  rw [viewsField] at viewsWithin
  have viewsPlain : objectRefOf viewsValue = none := record_plain viewsShape (by decide)
  refine ⟨limitsValid, committed, replayed, delivery, closure_transfer agree closure,
    fun logical inside => ?_, fun ref reached₂ p present₂ => ?_, generation, ?_,
    fun ref reached₂ kind p present₂ => ?_, founder, store, number, operation, request, answer,
    change, catalog, history_transfer agree closure authorityWithin authorityPlain authority,
    history_transfer agree closure requestsWithin requestsPlain requests,
    history_transfer agree closure answersWithin answersPlain answers,
    history_transfer agree closure changesWithin changesPlain changes, fun kind inside => ?_⟩
  · obtain ⟨p, means⟩ := meaning logical inside
    exact ⟨p, meaning_transfer agree closure (reachRoots logical inside) means⟩
  · have reached₁ := reach_backward agree reached₂
    have present₁ : w₁.records ref = some p := by
      rw [agree.records _ reached₁]
      exact present₂
    exact cross_transfer agree closure reached₁ present₁ (cross ref reached₁ p present₁)
  · rw [← agree.records _ rootReach]
    exact found
  · have reached₁ := reach_backward agree reached₂
    exact callers ref reached₁ kind p (by rw [agree.records _ reached₁]; exact present₂)
  · have named : indexName kind ∈ indexNames := by cases kind <;> decide
    obtain ⟨view, viewAt, viewShape⟩ := required_present (name := indexName kind) viewsShape
      (List.mem_map_of_mem (f := fun n => required n viewSchema) named)
    have viewField : field (field generation "views") (indexName kind) = view := by
      rw [viewsField]
      unfold field
      rw [viewAt]
      rfl
    have viewWithin := within_member viewsWithin viewsPlain viewAt
    rw [← viewField] at viewWithin viewShape
    have represented := views kind inside
    exact view_transfer agree closure viewWithin viewShape represented

end Transfer

end FvapiProof.Store.SnapshotLocal
