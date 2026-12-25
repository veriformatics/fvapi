import FvapiProof.Store.LiveStartup
import Fvapi.Store.DevBudget
import FvapiProof.Store.SurfacePrivate

open private Fvapi.Store.objectCompare Fvapi.Store.objectAddress Fvapi.Store.CandidateData.objects
  from Fvapi.Store.Candidates

/-! Store walks SW-K1 + SW-K5: each shipped consumer of the live set = its frozen counterpart over
the frozen closure reads (`R`) whenever the live set's keys are exactly `R` (`LiveExact`):
admission charges (SW-K5), model publication's dependency list, pins. -/
namespace FvapiProof.Store.LiveUse

open Fvapi.Store

/-! ### SW-K5: admission charges over the live set -/

theorem contains_ofList_live {live : LiveSet} {selected : List ObjectKey}
    (same : ∀ key, live.contains key = true ↔ key ∈ selected) :
    live.contains = (Std.HashSet.ofList selected).contains := by
  funext key
  rw [Std.HashSet.contains_ofList]
  cases h : live.contains key with
  | true =>
    have := (same key).mp h
    simp [this]
  | false =>
    have : key ∉ selected := fun inside => by rw [(same key).mpr inside] at h; cases h
    simp [this]

/-- F at every shipped site (`chargedBytesBy root.live.contains`) = the frozen charge over the
selected closure's hash set. -/
theorem chargedBytesBy_live {live : LiveSet} {selected : List ObjectKey}
    (same : ∀ key, live.contains key = true ↔ key ∈ selected) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Fvapi.Json.Value) :
    DevBudget.chargedBytesBy live.contains observe frame commands =
      DevBudget.chargedBytes (Std.HashSet.ofList selected) observe frame commands := by
  rw [contains_ofList_live same]
  exact DevBudget.chargedBytesBy_eq _ observe frame commands

/-- A at enqueue (`admissionResidentBy queued root.live.contains`) = the frozen charge over E-A55's
resident set. -/
theorem admissionBytesBy_live {live : LiveSet} {selected : List ObjectKey}
    (same : ∀ key, live.contains key = true ↔ key ∈ selected) (queued : Bool)
    (view : ObjectObservations) (frame : DevProtocol.Frame) (command : Fvapi.Json.Value) :
    DevBudget.admissionBytesBy (DevBudget.admissionResidentBy queued live.contains) view frame
      command =
      DevBudget.admissionBytes (DevBudget.admissionResident queued selected) view frame
        command := by
  have pointwise : DevBudget.admissionResidentBy queued live.contains =
      (DevBudget.admissionResident queued selected).contains := by
    funext key
    rw [contains_ofList_live same, DevBudget.admissionResidentBy_eq]
  rw [pointwise]
  exact DevBudget.admissionBytesBy_eq _ view frame command

/-! ### Model publication's dependencies -/

theorem foldl_insert_contains (keys : List ObjectKey) :
    ∀ (base : Std.HashSet ObjectKey) (key : ObjectKey),
      (keys.foldl (·.insert ·) base).contains key = (base.contains key || keys.contains key) := by
  induction keys with
  | nil => intro base key; simp
  | cons head tail ih =>
    intro base key
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    by_cases same : head = key
    · subst same
      simp
    · have different : (head == key) = false := by simp [same]
      have other : key ≠ head := fun h => same h.symm
      simp [different, other]

/-- The live publication's object list (`fresh` ∖ {generation}) = the frozen list (`after`'s
closure reads ∖ `before`'s ∖ {generation}), in order, whenever `fresh` = the after reads outside
the previous live set (`sealBatchLive_refines`) and that set = `before`'s closure reads. -/
theorem needed_live {fresh afterReads beforeReads : List ObjectKey} {live : LiveSet}
    (refined : fresh = afterReads.filter fun key => !live.contains key)
    (same : ∀ key, live.contains key = true ↔ key ∈ beforeReads) (generation : ObjectKey) :
    fresh.filter (fun key => key != generation) =
      afterReads.filter fun key =>
        !(beforeReads.foldl (·.insert ·) ({} : Std.HashSet ObjectKey)).contains key &&
          key != generation := by
  rw [refined, List.filter_filter]
  apply List.filter_congr
  intro key _
  rw [foldl_insert_contains, contains_ofList_live same, Std.HashSet.contains_ofList]
  simp [Bool.and_comm]

/-! ### Pins: the live backing = the frozen restriction -/

private instance : Ord (Bool × String) := lexOrd

private theorem object_compare_pair (first second : Bool × String) :
    Fvapi.Store.objectCompare first second = compare first second := by
  obtain ⟨first, a⟩ := first
  obtain ⟨second, b⟩ := second
  cases first <;> cases second <;> rfl

private instance : Std.TransCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => object_compare_pair first second
  rw [same]
  infer_instance

private instance : Std.LawfulEqCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => object_compare_pair first second
  rw [same]
  infer_instance

/-- A fold whose step writes at most its own key's address, with `get`'s value when present. -/
theorem fold_get {F : Std.TreeMap (Bool × String) Bytes Fvapi.Store.objectCompare → ObjectKey →
      Std.TreeMap (Bool × String) Bytes Fvapi.Store.objectCompare}
    {get : ObjectKey → Option Bytes}
    (spec : ∀ acc step key, (F acc step).get? (Fvapi.Store.objectAddress key) =
      if step = key then (get step).or (acc.get? (Fvapi.Store.objectAddress key))
      else acc.get? (Fvapi.Store.objectAddress key)) :
    ∀ (keys : List ObjectKey) (acc : Std.TreeMap (Bool × String) Bytes Fvapi.Store.objectCompare)
      (key : ObjectKey),
      (keys.foldl F acc).get? (Fvapi.Store.objectAddress key) =
        if key ∈ keys then (get key).or (acc.get? (Fvapi.Store.objectAddress key))
        else acc.get? (Fvapi.Store.objectAddress key) := by
  intro keys
  induction keys with
  | nil => intro acc key; simp
  | cons head tail ih =>
    intro acc key
    rw [List.foldl_cons, ih, spec]
    by_cases same : head = key
    · subst same
      by_cases inside : head ∈ tail
      · cases get head <;> simp [inside]
      · simp [inside]
    · by_cases inside : key ∈ tail
      · simp [inside, same]
      · have outside : key ∉ head :: tail := by simp [Ne.symm same, inside]
        simp [inside, outside, same]

theorem restrict_observe (data : CandidateData) (keys : List ObjectKey) (key : ObjectKey) :
    (data.restrict keys).observe key = if key ∈ keys then data.observe key else .missing := by
  unfold CandidateData.restrict CandidateData.observe
  dsimp only
  rw [fold_get (get := fun step =>
    (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress step))]
  · by_cases inside : key ∈ keys <;> simp [inside]
  · intro acc step other
    have address := FvapiProof.Store.Startup.object_address_injective step other
    cases found :
        (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress step) with
    | none =>
      simp only
      by_cases same : step = other <;> simp [same]
    | some bytes =>
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
        Std.LawfulEqCmp.compare_eq_iff_eq, address]
      by_cases same : step = other <;> simp [same]

/-- A pin's data reads exactly the frozen restriction to the selected closure: the live backing
holds the candidate's bytes on exactly the live keys, the live keys = the selected keys. -/
theorem pin_observe {data : CandidateData} {live : LiveSet} {keys selected : List ObjectKey}
    (backing : ∀ key, live.backing.observe key = if key ∈ keys then data.observe key else .missing)
    (same : ∀ key, key ∈ keys ↔ key ∈ selected) :
    (data.over live.backing).observe = (data.restrict selected).observe := by
  funext key
  have over : (data.over live.backing).observe key = live.backing.observe key := rfl
  rw [over, backing key, restrict_observe]
  by_cases inside : key ∈ keys
  · simp [inside, (same key).mp inside]
  · have gone : key ∉ selected := fun h => inside ((same key).mpr h)
    simp [inside, gone]

theorem pin_address (data backing : CandidateData) (selected : List ObjectKey) :
    (data.over backing).address = (data.restrict selected).address := rfl

/-- A size fold whose step adds `size key` and one object for every listed key. -/
theorem fold_size {F : Nat × Nat → ObjectKey → Nat × Nat} {size : ObjectKey → Nat} :
    ∀ (keys : List ObjectKey), (∀ acc key, key ∈ keys → F acc key = (acc.1 + size key, acc.2 + 1)) →
      ∀ acc, keys.foldl F acc = (acc.1 + (keys.map size).sum, acc.2 + keys.length) := by
  intro keys
  induction keys with
  | nil => intro _ acc; simp
  | cons head tail ih =>
    intro spec acc
    rw [List.foldl_cons, spec acc head List.mem_cons_self,
      ih (fun acc key inside => spec acc key (List.mem_cons_of_mem _ inside))]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Prod.mk.injEq]
    omega

/-- A pin's charge inputs = the frozen pin's: the live totals = `selectedSize` over the selected
closure (the same keys, distinct, every key held with its validated bytes). -/
theorem pin_totals {hash : Hash} {data : CandidateData} {live : LiveSet} {root : ObjectKey}
    {keys selected : List ObjectKey}
    (exact : FvapiProof.Store.LiveExact.Exact hash data.observe live root keys)
    (unique : selected.Nodup) (same : ∀ key, key ∈ keys ↔ key ∈ selected) :
    (live.bytes, live.objects) = data.selectedSize selected := by
  have perm : keys.Perm selected := (List.perm_ext_iff_of_nodup exact.nodup unique).mpr same
  have sizeAt : ∀ key ∈ keys, ∃ bytes, data.observe key = .bytes bytes ∧
      FvapiProof.Store.LiveCount.refBytes live key = bytes.length := by
    intro key inside
    obtain ⟨entry, found⟩ := (exact.support key).mpr inside
    obtain ⟨-, bytes, value, observed, read, -⟩ := exact.entry key entry found
    refine ⟨bytes, observed, ?_⟩
    simp only [FvapiProof.Store.LiveCount.refBytes, found, Option.map_some, Option.getD_some]
    exact (FvapiProof.Store.AdmissionLoans.readObject_ok_len read).symm
  unfold CandidateData.selectedSize
  rw [fold_size (size := FvapiProof.Store.LiveCount.refBytes live) selected]
  · rw [exact.bytes, exact.objects, perm.length_eq]
    simp only [Nat.zero_add]
    rw [(perm.map _).sum_nat]
  · intro acc key inside
    obtain ⟨bytes, observed, size⟩ := sizeAt key ((same key).mpr inside)
    simp [observed, size]

/-! ### The cursor charge: the frozen pin's restricted-map totals -/

theorem restrict_get (data : CandidateData) (keys : List ObjectKey) (key : ObjectKey) :
    (Fvapi.Store.CandidateData.objects (data.restrict keys)).get? (Fvapi.Store.objectAddress key) =
      if key ∈ keys then
        (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress key)
      else none := by
  unfold CandidateData.restrict
  dsimp only
  rw [fold_get (get := fun step =>
    (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress step))]
  · by_cases inside : key ∈ keys <;> simp [inside]
  · intro acc step other
    have address := FvapiProof.Store.Startup.object_address_injective step other
    cases found :
        (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress step) with
    | none =>
      simp only
      by_cases same : step = other <;> simp [same]
    | some bytes =>
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
        Std.LawfulEqCmp.compare_eq_iff_eq, address]
      by_cases same : step = other <;> simp [same]

/-- The object key at an address (every address is one). -/
def keyAt (address : Bool × String) : ObjectKey :=
  ⟨if address.1 then .record else .blob, ⟨address.2⟩⟩

theorem address_keyAt (address : Bool × String) :
    Fvapi.Store.objectAddress (keyAt address) = address := by
  obtain ⟨record, hex⟩ := address
  cases record <;> rfl

theorem nodup_map_inj {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun member => ?_, nodup_map_inj inj tail⟩
    obtain ⟨b, inside, same⟩ := List.mem_map.mp member
    exact absent (inj b a same ▸ inside)

/-- The bytes `data` holds at `key` (none ⇒ `[]`). -/
def observedBytes (data : CandidateData) (key : ObjectKey) : Bytes :=
  match data.observe key with
  | .bytes bytes => bytes
  | _ => []

/-- The frozen pin's restricted map holds exactly the selected keys' bytes: its byte + object
totals = `selectedSize` (every selected key held, keys distinct). -/
theorem restrict_totals (data : CandidateData) (selected : List ObjectKey)
    (unique : selected.Nodup)
    (held : ∀ key ∈ selected, ∃ bytes, data.observe key = .bytes bytes) :
    ((data.restrict selected).byteCount, (data.restrict selected).objectCount) =
      data.selectedSize selected := by
  have bytesOf : ∀ key ∈ selected, (Fvapi.Store.CandidateData.objects data).get?
      (Fvapi.Store.objectAddress key) = some (observedBytes data key) := by
    intro key inside
    obtain ⟨bytes, observed⟩ := held key inside
    have stored := observed
    unfold CandidateData.observe at stored
    cases found : (Fvapi.Store.CandidateData.objects data).get? (Fvapi.Store.objectAddress key) with
    | none => rw [found] at stored; cases stored
    | some value =>
      rw [found] at stored
      simp only [Option.map_some, Option.getD_some, SourceRead.bytes.injEq] at stored
      subst stored
      simp [observedBytes, observed]
  have perm : (Fvapi.Store.CandidateData.objects (data.restrict selected)).toList.Perm
      (selected.map fun key => (Fvapi.Store.objectAddress key, observedBytes data key)) := by
    apply (List.perm_ext_iff_of_nodup _ _).mpr
    · intro pair
      obtain ⟨address, bytes⟩ := pair
      rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, ← Std.TreeMap.get?_eq_getElem?,
        ← address_keyAt address, restrict_get, List.mem_map]
      constructor
      · intro found
        by_cases inside : keyAt address ∈ selected
        · simp only [inside, ↓reduceIte, bytesOf _ inside, Option.some.injEq] at found
          exact ⟨keyAt address, inside, by rw [found]⟩
        · simp [inside] at found
      · rintro ⟨key, inside, same⟩
        simp only [Prod.mk.injEq] at same
        obtain ⟨keyEq, bytesEq⟩ := same
        have keyIs : key = keyAt address :=
          (FvapiProof.Store.Startup.object_address_injective _ _).mp keyEq
        subst keyIs
        simp only [inside, ↓reduceIte]
        rw [bytesOf _ inside, bytesEq]
    · exact (Std.TreeMap.distinct_keys_toList).imp fun {a b} different same =>
        different (by rw [same]; exact Std.LawfulEqCmp.compare_eq_iff_eq.mpr rfl)
    · exact nodup_map_inj (fun a b same => by
        simp only [Prod.mk.injEq] at same
        exact (FvapiProof.Store.Startup.object_address_injective a b).mp same.1) unique
  have foldSum : ∀ (pairs : List ((Bool × String) × Bytes)) (start : Nat),
      pairs.foldl (fun count pair => count + pair.2.length) start =
        start + (pairs.map fun pair => pair.2.length).sum := by
    intro pairs
    induction pairs with
    | nil => intro start; simp
    | cons head tail ih =>
      intro start
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons]
      omega
  unfold CandidateData.selectedSize CandidateData.byteCount CandidateData.objectCount
  rw [Std.TreeMap.foldl_eq_foldl_toList, ← Std.TreeMap.length_toList, perm.length_eq,
    List.length_map, fold_size (size := fun key => (observedBytes data key).length) selected]
  · simp only
    rw [foldSum, (perm.map _).sum_nat]
    simp [List.map_map, Function.comp_def]
  · intro acc key inside
    obtain ⟨bytes, observed⟩ := held key inside
    simp [observedBytes, observed]

end FvapiProof.Store.LiveUse
