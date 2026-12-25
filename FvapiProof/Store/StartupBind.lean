import FvapiProof.Store.StartupCandidates
import FvapiProof.Store.StartupProject
import FvapiProof.Store.Formats.Meaning
import Fvapi.Store.Startup

open private Fvapi.Store.logicalCompare Fvapi.Store.logicalAddress Fvapi.Store.CandidateData.logical
  from Fvapi.Store.Candidates
open private Fvapi.Store.Startup.bindMember Fvapi.Store.Startup.bindEffect
  Fvapi.Store.Startup.bindReceipt Fvapi.Store.Startup.bindDescriptor
  Fvapi.Store.Startup.record Fvapi.Store.Startup.graph Fvapi.Store.Startup.entry
  from Fvapi.Store.Startup

/-! S3-b: `CandidateData.bind` changes logical bindings alone (bytes + world unchanged), binds
the named key, and keeps every other key's address. -/
namespace FvapiProof.Store.StartupBind

open Fvapi.Store Fvapi.Json

private instance : Ord (String × Nat) := lexOrd
private instance : Ord (String × String × Nat) := lexOrd
private instance : Ord (Nat × String × String × Nat) := lexOrd

theorem logical_compare_lex (first second : Nat × String × String × Nat) :
    Fvapi.Store.logicalCompare first second = compare first second := by
  obtain ⟨a, b, c, d⟩ := first
  obtain ⟨a', b', c', d'⟩ := second
  simp only [Fvapi.Store.logicalCompare, compare, compareLex, compareOn]
  cases compare a a' <;> cases compare b b' <;> cases compare c c' <;> rfl

private instance : Std.TransCmp Fvapi.Store.logicalCompare := by
  have same : Fvapi.Store.logicalCompare =
      (compare : Nat × String × String × Nat → Nat × String × String × Nat → Ordering) :=
    funext fun first => funext fun second => logical_compare_lex first second
  rw [same]
  infer_instance

private instance : Std.LawfulEqCmp Fvapi.Store.logicalCompare := by
  have same : Fvapi.Store.logicalCompare =
      (compare : Nat × String × String × Nat → Nat × String × String × Nat → Ordering) :=
    funext fun first => funext fun second => logical_compare_lex first second
  rw [same]
  infer_instance

/-- Left inverse of the private `logicalAddress` key encoding. -/
private def fromAddress : Nat × String × String × Nat → Option LogicalRef
  | (0, id, _, revision) => some (.entry ⟨id, revision⟩)
  | (1, caller, id, _) => some (.origin caller id)
  | (2, caller, id, revision) => some (.row caller id revision)
  | (3, _, _, ordinal) => some (.audit ordinal)
  | (4, caller, id, _) => some (.answer caller id)
  | (5, id, _, revision) => some (.admission ⟨id, revision⟩)
  | (6, _, _, operation) => some (.delivery operation)
  | (7, kind, hex, bytes) => (kindOfName kind).map fun kind => .descriptor ⟨kind, ⟨hex⟩, bytes⟩
  | _ => none

private theorem from_logical_address (logical : LogicalRef) :
    fromAddress (Fvapi.Store.logicalAddress logical) = some logical := by
  cases logical with
  | descriptor ref =>
    obtain ⟨kind, ⟨hex⟩, bytes⟩ := ref
    simp [fromAddress, Fvapi.Store.logicalAddress, FvapiProof.Store.Formats.kind_of_name_self]
  | _ => rfl

theorem logical_address_injective {first second : LogicalRef}
    (same : Fvapi.Store.logicalAddress first = Fvapi.Store.logicalAddress second) :
    first = second := by
  have images := congrArg fromAddress same
  rw [from_logical_address, from_logical_address] at images
  exact Option.some.inj images

private theorem logical_insert_get
    (map : Std.TreeMap (Nat × String × String × Nat) (LogicalRef × AnyRecordRef)
      Fvapi.Store.logicalCompare)
    (inserted selected : Nat × String × String × Nat) (value : LogicalRef × AnyRecordRef) :
    (map.insert inserted value).get? selected =
      if Fvapi.Store.logicalCompare inserted selected = .eq then some value
      else map.get? selected :=
  Std.TreeMap.getElem?_insert

theorem bind_physical {data data' : CandidateData} {logical : LogicalRef} {ref : AnyRecordRef}
    (bound : data.bind logical ref = .ok data') :
    data'.observe = data.observe ∧ data'.world = data.world := by
  unfold CandidateData.bind at bound
  dsimp only at bound
  split at bound
  · split at bound
    · cases bound
      exact ⟨rfl, rfl⟩
    · cases bound
  · cases bound
    exact ⟨rfl, rfl⟩

theorem bind_address {data data' : CandidateData} {logical : LogicalRef} {ref : AnyRecordRef}
    (bound : data.bind logical ref = .ok data') (other : LogicalRef) :
    data'.address other = if other = logical then ref else data.address other := by
  unfold CandidateData.bind at bound
  dsimp only at bound
  split at bound
  · rename_i existing stored found
    split at bound
    · rename_i same
      obtain ⟨rfl, rfl⟩ := same
      cases bound
      by_cases equal : other = existing
      · subst equal
        rw [Std.TreeMap.get?_eq_getElem?] at found
        simp [CandidateData.address, found]
      · simp [equal]
    · cases bound
  · rename_i missing
    cases bound
    unfold CandidateData.address
    simp only [logical_insert_get, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases equal : other = logical
    · subst equal
      simp
    · have keys : Fvapi.Store.logicalAddress logical ≠ Fvapi.Store.logicalAddress other :=
        fun same => equal (logical_address_injective same).symm
      simp [keys, equal]

/-- Physical bytes + decoded world, the part replay must never change. -/
def SamePhysical (data data' : CandidateData) : Prop :=
  data'.observe = data.observe ∧ data'.world = data.world

theorem SamePhysical.trans {a b c : CandidateData} (first : SamePhysical a b)
    (second : SamePhysical b c) : SamePhysical a c :=
  ⟨second.1.trans first.1, second.2.trans first.2⟩

theorem bindMember_physical {world : World} {data data' : CandidateData} {effect : Value}
    {name : String} {kind : Kind} {logical : Value → LogicalRef}
    (bound : Fvapi.Store.Startup.bindMember world data effect name kind logical = .ok data') :
    SamePhysical data data' := by
  unfold Fvapi.Store.Startup.bindMember at bound
  split at bound
  · cases bound
    exact ⟨rfl, rfl⟩
  · rename_i value _
    rcases recorded : Fvapi.Store.Startup.record world value kind with _ | ⟨ref, payload⟩
    · simp [recorded, bind, Except.bind] at bound
    · simp only [recorded, bind, Except.bind] at bound
      exact bind_physical bound

theorem bindReceipt_physical {world : World} {data data' : CandidateData} {effect : Value}
    (bound : Fvapi.Store.Startup.bindReceipt world data effect = .ok data') :
    SamePhysical data data' := by
  unfold Fvapi.Store.Startup.bindReceipt at bound
  split at bound
  · cases bound
    exact ⟨rfl, rfl⟩
  · rename_i value _
    simp only [bind, Except.bind] at bound
    split at bound
    · rename_i ref _
      split at bound
      · rcases recorded : Fvapi.Store.Startup.record world value Kind.admissionReceipt with
          _ | ⟨_, payload⟩
        · simp [recorded] at bound
        · simp only [recorded] at bound
          exact bind_physical bound
      · exact bind_physical bound
      · simp [Fvapi.Store.Startup.graph] at bound
    · simp [Fvapi.Store.Startup.graph] at bound

theorem bindDescriptor_physical {data data' : CandidateData} {effect : Value}
    (bound : Fvapi.Store.Startup.bindDescriptor data effect = .ok data') :
    SamePhysical data data' := by
  unfold Fvapi.Store.Startup.bindDescriptor at bound
  split at bound
  · cases bound
    exact ⟨rfl, rfl⟩
  · split at bound
    · exact bind_physical bound
    · simp [Fvapi.Store.Startup.graph] at bound

/-- Replay's per-event binding never changes the candidate bytes or decoded world. -/
theorem bindEffect_physical {state : State} {world : World} {data data' : CandidateData}
    {effect : Value}
    (bound : Fvapi.Store.Startup.bindEffect state world data effect = .ok data') :
    SamePhysical data data' := by
  unfold Fvapi.Store.Startup.bindEffect at bound
  simp only [bind, Except.bind] at bound
  split at bound
  · cases bound
  rename_i d₁ h₁
  split at bound
  · cases bound
  rename_i d₂ h₂
  split at bound
  · cases bound
  rename_i d₃ h₃
  split at bound
  · cases bound
  rename_i d₄ h₄
  split at bound
  · cases bound
  rename_i d₅ h₅
  split at bound
  · cases bound
  rename_i d₆ h₆
  exact (bindMember_physical h₁).trans ((bindMember_physical h₂).trans
    ((bindMember_physical h₃).trans ((bindMember_physical h₄).trans
      ((bindMember_physical h₅).trans ((bindReceipt_physical h₆).trans
        (bindDescriptor_physical bound))))))

/-! S3 completeness: replay's binding map holds exactly the replayed roots at one address map. -/

/-- `data` binds exactly `roots`, each at `address`. -/
def Bound (data : CandidateData) (address : AddressMap) (roots : List LogicalRef) : Prop :=
  (∀ logical ∈ roots, (Fvapi.Store.CandidateData.logical data).get?
      (Fvapi.Store.logicalAddress logical) = some (logical, address logical)) ∧
  ∀ logical, logical ∉ roots → (Fvapi.Store.CandidateData.logical data).get?
      (Fvapi.Store.logicalAddress logical) = none

theorem Bound.congr {data : CandidateData} {address : AddressMap} {roots roots' : List LogicalRef}
    (bound : Bound data address roots) (same : ∀ logical, logical ∈ roots ↔ logical ∈ roots') :
    Bound data address roots' :=
  ⟨fun logical member => bound.1 logical ((same logical).mpr member),
    fun logical outside => bound.2 logical fun member => outside ((same logical).mp member)⟩

theorem bound_empty {data : CandidateData} {address : AddressMap}
    (empty : Fvapi.Store.CandidateData.logical data = {}) : Bound data address [] := by
  refine ⟨fun _ member => by simp at member, fun logical _ => ?_⟩
  rw [empty]
  simp [Std.TreeMap.get?_eq_getElem?]

theorem bound_address {data : CandidateData} {address : AddressMap} {roots : List LogicalRef}
    (bound : Bound data address roots) {logical : LogicalRef} (member : logical ∈ roots) :
    data.address logical = address logical := by
  unfold CandidateData.address
  rw [bound.1 logical member]
  simp

theorem bind_fresh {data : CandidateData} {address : AddressMap} {roots : List LogicalRef}
    (bound : Bound data address roots) {logical : LogicalRef} (fresh : logical ∉ roots) :
    ∃ data', data.bind logical (address logical) = .ok data' ∧
      Bound data' address (roots ++ [logical]) ∧ SamePhysical data data' := by
  have missing := bound.2 logical fresh
  unfold CandidateData.bind
  dsimp only
  simp only [missing]
  refine ⟨_, rfl, ⟨fun other member => ?_, fun other outside => ?_⟩, ⟨rfl, rfl⟩⟩
  · dsimp only
    simp only [logical_insert_get, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases equal : other = logical
    · subst equal
      simp
    · have keys : Fvapi.Store.logicalAddress logical ≠ Fvapi.Store.logicalAddress other :=
        fun same => equal (logical_address_injective same).symm
      have inside : other ∈ roots := by simpa [equal] using member
      have stored := bound.1 other inside
      rw [Std.TreeMap.get?_eq_getElem?] at stored
      simp [keys, stored]
  · dsimp only
    have equal : other ≠ logical := fun same => outside (by simp [same])
    have keys : Fvapi.Store.logicalAddress logical ≠ Fvapi.Store.logicalAddress other :=
      fun same => equal (logical_address_injective same).symm
    have notInside : other ∉ roots := fun inside => outside (by simp [inside])
    have absent := bound.2 other notInside
    rw [Std.TreeMap.get?_eq_getElem?] at absent
    simp only [logical_insert_get, Std.LawfulEqCmp.compare_eq_iff_eq]
    simpa [keys] using absent

theorem bindMember_bound {world : World} {data : CandidateData} {effect : Value} {name : String}
    {kind : Kind} {logical : Value → LogicalRef} {address : AddressMap} {roots : List LogicalRef}
    (bound : Bound data address roots) (root : Option LogicalRef)
    (present : member effect name = root.map fun l => refValue (address l))
    (stored : ∀ l ∈ root, (address l).kind = kind ∧
      ∃ payload, world.records (address l) = some payload ∧ logical payload = l)
    (fresh : ∀ l ∈ root, l ∉ roots) :
    ∃ data', Fvapi.Store.Startup.bindMember world data effect name kind logical = .ok data' ∧
      Bound data' address (roots ++ root.toList) ∧ SamePhysical data data' := by
  unfold Fvapi.Store.Startup.bindMember
  cases root with
  | none =>
    simp only [Option.map] at present
    simp only [present]
    exact ⟨data, rfl, by simpa using bound, ⟨rfl, rfl⟩⟩
  | some l =>
    obtain ⟨kindAt, payload, recorded, key⟩ := stored l rfl
    obtain ⟨data', ran, bound', physical⟩ := bind_fresh bound (fresh l rfl)
    simp only [Option.map] at present
    simp only [present, StartupProject.record_ref kindAt recorded, bind, Except.bind, key, ran]
    exact ⟨data', rfl, by simpa using bound', physical⟩

/-- A receipt root's stored facts: admission receipts name their entry; delivery receipts carry
the event's operation. -/
def ReceiptStored (world : World) (address : AddressMap) (operation : Nat) :
    LogicalRef → Prop
  | .admission identity => (address (.admission identity)).kind = .admissionReceipt ∧
      ∃ payload, world.records (address (.admission identity)) = some payload ∧
        Fvapi.Store.Startup.entry (field payload "entry") = identity
  | .delivery op => (address (.delivery op)).kind = .deliveryReceipt ∧ op = operation
  | _ => False

theorem bindReceipt_bound {world : World} {data : CandidateData} {effect : Value}
    {address : AddressMap} {roots : List LogicalRef} (bound : Bound data address roots)
    (root : Option LogicalRef)
    (present : member effect "receipt" = root.map fun l => refValue (address l))
    (stored : ∀ l ∈ root, ReceiptStored world address (numberAt effect "operation") l)
    (fresh : ∀ l ∈ root, l ∉ roots) :
    ∃ data', Fvapi.Store.Startup.bindReceipt world data effect = .ok data' ∧
      Bound data' address (roots ++ root.toList) ∧ SamePhysical data data' := by
  unfold Fvapi.Store.Startup.bindReceipt
  cases root with
  | none =>
    simp only [Option.map] at present
    simp only [present]
    exact ⟨data, rfl, by simpa using bound, ⟨rfl, rfl⟩⟩
  | some l =>
    simp only [Option.map] at present
    obtain ⟨data', ran, bound', physical⟩ := bind_fresh bound (fresh l rfl)
    have facts := stored l rfl
    cases l with
    | admission identity =>
      obtain ⟨kindAt, payload, recorded, key⟩ := facts
      simp only [present, FvapiProof.Store.Formats.object_ref_value, kindAt, bind, Except.bind,
        StartupProject.record_ref kindAt recorded, key, ran]
      exact ⟨data', rfl, by simpa using bound', physical⟩
    | delivery op =>
      obtain ⟨kindAt, opAt⟩ := facts
      simp only [present, FvapiProof.Store.Formats.object_ref_value, kindAt, ← opAt, ran]
      exact ⟨data', rfl, by simpa using bound', physical⟩
    | _ => exact facts.elim

theorem bindDescriptor_bound {data : CandidateData} {effect : Value} {address : AddressMap}
    {roots : List LogicalRef} (bound : Bound data address roots) (root : Option LogicalRef)
    (present : member effect "descriptor" = root.map fun l => refValue (address l))
    (stored : ∀ l ∈ root, ∃ ref, l = .descriptor ref ∧ address l = ref)
    (fresh : ∀ l ∈ root, l ∉ roots) :
    ∃ data', Fvapi.Store.Startup.bindDescriptor data effect = .ok data' ∧
      Bound data' address (roots ++ root.toList) ∧ SamePhysical data data' := by
  unfold Fvapi.Store.Startup.bindDescriptor
  cases root with
  | none =>
    simp only [Option.map] at present
    simp only [present]
    exact ⟨data, rfl, by simpa using bound, ⟨rfl, rfl⟩⟩
  | some l =>
    simp only [Option.map] at present
    obtain ⟨ref, rfl, same⟩ := stored l rfl
    obtain ⟨data', ran, bound', physical⟩ := bind_fresh bound (fresh _ rfl)
    rw [same] at ran
    simp only [present, FvapiProof.Store.Formats.object_ref_value, same, ran]
    exact ⟨data', rfl, by simpa using bound', physical⟩

/-- The event root carrying member `name` (committed events carry at most one per name). -/
def rootNamed (e : Event) (name : String) : Option LogicalRef :=
  e.roots.find? fun l => rootMember l == name

theorem rootNamed_mem {e : Event} {name : String} {l : LogicalRef}
    (named : rootNamed e name = some l) : l ∈ e.roots ∧ rootMember l = name := by
  unfold rootNamed at named
  exact ⟨List.mem_of_find?_eq_some named, by simpa using List.find?_some named⟩

theorem event_member (address : AddressMap) (e : Event) (name : String)
    (notOperation : name ≠ "operation") (notGeneration : name ≠ "generation")
    (notCommand : name ≠ "command") (notCaller : name ≠ "caller_id") :
    member (eventValue address e) name = (rootNamed e name).map fun l => refValue (address l) := by
  simp only [eventValue, jsonObject, StartupProject.member_object, List.find?_append,
    List.find?_map, rootNamed]
  simp [Ne.symm notOperation, Ne.symm notGeneration, Ne.symm notCommand, Ne.symm notCaller,
    Function.comp_def, Option.map_map]

theorem event_operation (address : AddressMap) (e : Event) :
    numberAt (eventValue address e) "operation" = e.operation := by
  simp [eventValue, jsonObject, StartupProject.member_object, numberAt]

theorem event_generation (address : AddressMap) (e : Event) :
    numberAt (eventValue address e) "generation" = e.generation := by
  simp [eventValue, jsonObject, StartupProject.member_object, numberAt]

theorem fresh_named {roots : List LogicalRef} {e : Event} (fresh : ∀ l ∈ e.roots, l ∉ roots)
    (name : String) (earlier : List String) (notEarlier : name ∉ earlier) :
    ∀ l ∈ rootNamed e name, l ∉ roots ++ earlier.flatMap fun n => (rootNamed e n).toList := by
  intro l lAt inside
  have named : rootNamed e name = some l := lAt
  obtain ⟨member, nameEq⟩ := rootNamed_mem named
  rcases List.mem_append.mp inside with old | later
  · exact fresh l member old
  · obtain ⟨n, nIn, lIn⟩ := List.mem_flatMap.mp later
    have other : rootNamed e n = some l := by simpa using lIn
    exact notEarlier (((rootNamed_mem other).2.symm.trans nameEq) ▸ nIn)

/-- Per-root stored facts `bindEffect` reads (production payload fields at the address map). -/
def RootStored (state : State) (world : World) (address : AddressMap) (operation : Nat) :
    LogicalRef → Prop
  | .audit ordinal => ordinal = state.counters.request + 1 ∧
      (address (.audit ordinal)).kind = .requestRecord ∧
      ∃ payload, world.records (address (.audit ordinal)) = some payload
  | .origin caller id => (address (.origin caller id)).kind = .rowOrigin ∧
      ∃ payload, world.records (address (.origin caller id)) = some payload ∧
        textAt payload "caller_id" = caller ∧ textAt payload "id" = id
  | .row caller id revision => (address (.row caller id revision)).kind = .rowRevision ∧
      ∃ payload, world.records (address (.row caller id revision)) = some payload ∧
        textAt payload "caller_id" = caller ∧ textAt payload "id" = id ∧
        numberAt payload "revision" = revision
  | .entry identity => (address (.entry identity)).kind = .entryRevision ∧
      ∃ payload, world.records (address (.entry identity)) = some payload ∧
        Fvapi.Store.Startup.entry payload = identity
  | .answer caller id => (address (.answer caller id)).kind = .answer ∧
      ∃ payload, world.records (address (.answer caller id)) = some payload ∧
        textAt payload "caller_id" = caller ∧ textAt payload "id" = id
  | .admission identity => ReceiptStored world address operation (.admission identity)
  | .delivery op => ReceiptStored world address operation (.delivery op)
  | .descriptor ref => address (.descriptor ref) = ref

/-- Replay's per-event binding succeeds on a stored event whose roots are fresh, carry distinct
member names and resolve to their stored records; it binds exactly those roots. -/
theorem bindEffect_bound {state : State} {world : World} {data : CandidateData}
    {address : AddressMap} {roots : List LogicalRef} {e : Event}
    (bound : Bound data address roots) (fresh : ∀ l ∈ e.roots, l ∉ roots)
    (single : ∀ l ∈ e.roots, ∀ l' ∈ e.roots, rootMember l = rootMember l' → l = l')
    (stored : ∀ l ∈ e.roots, RootStored state world address e.operation l) :
    ∃ data', Fvapi.Store.Startup.bindEffect state world data (eventValue address e) = .ok data' ∧
      Bound data' address (roots ++ e.roots) ∧ SamePhysical data data' := by
  have facts : ∀ {name l}, rootNamed e name = some l →
      rootMember l = name ∧ RootStored state world address e.operation l := fun named =>
    ⟨(rootNamed_mem named).2, stored _ (rootNamed_mem named).1⟩
  obtain ⟨d₁, h₁, b₁, p₁⟩ := bindMember_bound
    (logical := fun _ => LogicalRef.audit (state.counters.request + 1)) (kind := .requestRecord)
    (world := world) bound (rootNamed e "request")
    (event_member address e "request" (by simp) (by simp) (by simp) (by simp))
    (by
      intro l lAt
      obtain ⟨nameEq, stored⟩ := facts lAt
      cases l <;> simp [rootMember] at nameEq
      obtain ⟨ordinalAt, kindAt, payload, recorded⟩ := stored
      exact ⟨kindAt, payload, recorded, by rw [ordinalAt]⟩)
    (by simpa using fresh_named fresh "request" [] (by simp))
  obtain ⟨d₂, h₂, b₂, p₂⟩ := bindMember_bound
    (logical := fun p => LogicalRef.origin (textAt p "caller_id") (textAt p "id"))
    (kind := .rowOrigin) (world := world) b₁ (rootNamed e "origin")
    (event_member address e "origin" (by simp) (by simp) (by simp) (by simp))
    (by
      intro l lAt
      obtain ⟨nameEq, stored⟩ := facts lAt
      cases l <;> simp [rootMember] at nameEq
      obtain ⟨kindAt, payload, recorded, caller, id⟩ := stored
      exact ⟨kindAt, payload, recorded, by rw [caller, id]⟩)
    (by simpa using fresh_named fresh "origin" ["request"] (by simp))
  obtain ⟨d₃, h₃, b₃, p₃⟩ := bindMember_bound
    (logical := fun p => LogicalRef.row (textAt p "caller_id") (textAt p "id")
      (numberAt p "revision"))
    (kind := .rowRevision) (world := world) b₂ (rootNamed e "row")
    (event_member address e "row" (by simp) (by simp) (by simp) (by simp))
    (by
      intro l lAt
      obtain ⟨nameEq, stored⟩ := facts lAt
      cases l <;> simp [rootMember] at nameEq
      obtain ⟨kindAt, payload, recorded, caller, id, revision⟩ := stored
      exact ⟨kindAt, payload, recorded, by rw [caller, id, revision]⟩)
    (by simpa using fresh_named fresh "row" ["request", "origin"] (by simp))
  obtain ⟨d₄, h₄, b₄, p₄⟩ := bindMember_bound
    (logical := fun p => LogicalRef.entry (Fvapi.Store.Startup.entry p))
    (kind := .entryRevision) (world := world) b₃ (rootNamed e "entry")
    (event_member address e "entry" (by simp) (by simp) (by simp) (by simp))
    (by
      intro l lAt
      obtain ⟨nameEq, stored⟩ := facts lAt
      cases l <;> simp [rootMember] at nameEq
      obtain ⟨kindAt, payload, recorded, identity⟩ := stored
      exact ⟨kindAt, payload, recorded, by rw [identity]⟩)
    (by simpa using fresh_named fresh "entry" ["request", "origin", "row"] (by simp))
  obtain ⟨d₅, h₅, b₅, p₅⟩ := bindMember_bound
    (logical := fun p => LogicalRef.answer (textAt p "caller_id") (textAt p "id"))
    (kind := .answer) (world := world) b₄ (rootNamed e "answer")
    (event_member address e "answer" (by simp) (by simp) (by simp) (by simp))
    (by
      intro l lAt
      obtain ⟨nameEq, stored⟩ := facts lAt
      cases l <;> simp [rootMember] at nameEq
      obtain ⟨kindAt, payload, recorded, caller, id⟩ := stored
      exact ⟨kindAt, payload, recorded, by rw [caller, id]⟩)
    (by simpa using fresh_named fresh "answer" ["request", "origin", "row", "entry"] (by simp))
  obtain ⟨d₆, h₆, b₆, p₆⟩ := bindReceipt_bound (world := world) b₅ (rootNamed e "receipt")
    (event_member address e "receipt" (by simp) (by simp) (by simp) (by simp))
    (by
      intro l lAt
      obtain ⟨nameEq, stored⟩ := facts lAt
      rw [event_operation]
      cases l <;> simp [rootMember] at nameEq
      · exact stored
      · exact stored)
    (by
      simpa using fresh_named fresh "receipt" ["request", "origin", "row", "entry", "answer"]
        (by simp))
  obtain ⟨d₇, h₇, b₇, p₇⟩ := bindDescriptor_bound b₆ (rootNamed e "descriptor")
    (event_member address e "descriptor" (by simp) (by simp) (by simp) (by simp))
    (by
      intro l lAt
      obtain ⟨nameEq, stored⟩ := facts lAt
      cases l <;> simp [rootMember] at nameEq
      exact ⟨_, rfl, stored⟩)
    (by
      simpa using fresh_named fresh "descriptor"
        ["request", "origin", "row", "entry", "answer", "receipt"] (by simp))
  refine ⟨d₇, ?_, b₇.congr ?_, p₁.trans (p₂.trans (p₃.trans (p₄.trans (p₅.trans
    (p₆.trans p₇)))))⟩
  · unfold Fvapi.Store.Startup.bindEffect
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, bind, Except.bind]
  · have found : ∀ l ∈ e.roots, rootNamed e (rootMember l) = some l := by
      intro l member
      unfold rootNamed
      cases search : e.roots.find? (fun l' => rootMember l' == rootMember l) with
      | none => exact absurd (List.find?_eq_none.mp search l member) (by simp)
      | some l' =>
        have same : rootMember l' = rootMember l := by simpa using List.find?_some search
        rw [single l' (List.mem_of_find?_eq_some search) l member same]
    intro l
    simp only [List.mem_append, Option.mem_toList, or_assoc]
    constructor
    · rintro (old | h | h | h | h | h | h | h)
      · exact Or.inl old
      all_goals exact Or.inr (rootNamed_mem h).1
    · rintro (old | member)
      · exact Or.inl old
      · have named := found l member
        cases l <;> simp only [rootMember] at named <;> simp [named]

/-- Replay's event comparison reads the binding map at the event's roots alone. -/
theorem event_value_bound {data : CandidateData} {address : AddressMap} {roots : List LogicalRef}
    (bound : Bound data address roots) {e : Event} (inside : ∀ l ∈ e.roots, l ∈ roots) :
    eventValue data.address e = eventValue address e := by
  unfold eventValue
  congr 2
  apply List.map_congr_left
  intro l member
  rw [bound_address bound (inside l member)]

end FvapiProof.Store.StartupBind
