import FvapiProof.Store.AdmissionResident
import FvapiRef.Store.CostCarry

/-! E-A40 C2′: the μ carry (`FvapiRef/Store/CostCarry.lean`) under the guards' rules = arithmetic
over a logical carry, never native memory. (1) per-key cases: a resident key + an unowned stored
blob add 0, an owned or record source adds `sourceHeld`, an absent key adds `absent`;
(2) `charged_le_carry` + `admission_le_carry`: the guards F and A ≤ the carry + their decoded
copies; `ticketCarry_isSome`: the certified carry exists exactly when A admits;
(3) `carry_le_ticket`: per command, a drain's carry over observations that `Agree` with the
admission view, the resident set only grown, ≤ the certified carry; `carry_le_sum`: a batch's
carry ≤ the sum of its single commands' (per-command ownership) given the frame part bound;
`drain_carry_le` + `drain_carry_le_queue`: a drain prefix's carry ≤ Σ its tickets' certified
carries (not ≤ their admitted `retained`, which the queue sums). Premises = C3b/C3c's (`hadm`,
`Agree`, resident growth or `hhead`) + the frame part bound (as C3b's header bound: the enqueue
header holds op + ticket + command); the driver binds them (HOLD). -/



namespace FvapiProof.Store.CostCarry

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.Cost FvapiProof.Store.CostJson FvapiProof.Store.CostBound
open FvapiProof.Store.CostInput FvapiProof.Store.AdmissionWalk

/-! ### Charge arithmetic -/

theorem sum_map_bytes {α : Type} (G : α → Charge) : ∀ l : List α,
    (sum (l.map G)).bytes = (l.map fun a => (G a).bytes).sum
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, sum_cons', add_bytes, sum_map_bytes G l, List.map_cons, List.sum_cons]

theorem sourceHeld_bytes (m : Nat) : (sourceHeld m).bytes = m + 268 := by
  simp only [sourceHeld, add_bytes, libc, treeNode, pair, ctor, stringObj]
  omega

theorem refCharge_bytes : refCharge.bytes = 128 := rfl

theorem sum_map_add3 {α : Type} (a b e : α → Nat) : ∀ l : List α,
    (l.map fun x => a x + b x + e x).sum = (l.map a).sum + (l.map b).sum + (l.map e).sum
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_add3 a b e l]
    omega

/-! ### (1) One key -/

theorem keyHeld_resident (R owned : Std.HashSet ObjectKey) (D : ObjectObservations)
    (absent : ObjectKey → Charge) (k : ObjectKey) (h : R.contains k = true) :
    keyHeld R owned D absent k = {} := by
  simp [keyHeld, h]

theorem keyHeld_unowned (R owned : Std.HashSet ObjectKey) (D : ObjectObservations)
    (absent : ObjectKey → Charge) (k : ObjectKey) (b : Bytes) (hr : R.contains k = false)
    (hD : D k = .bytes b) (hb : k.space = .blob) (ho : owned.contains k = false) :
    keyHeld R owned D absent k = {} := by
  simp [keyHeld, hr, hD, hb, ho]

theorem keyHeld_stored (R owned : Std.HashSet ObjectKey) (D : ObjectObservations)
    (absent : ObjectKey → Charge) (k : ObjectKey) (b : Bytes) (hr : R.contains k = false)
    (hD : D k = .bytes b) (ho : k.space = .blob → owned.contains k = true) :
    keyHeld R owned D absent k = sourceHeld b.size := by
  by_cases hb : k.space = .blob
  · simp [keyHeld, hr, hD, hb, ho hb]
  · simp [keyHeld, hr, hD, hb]

theorem keyHeld_absent (R owned : Std.HashSet ObjectKey) (D : ObjectObservations)
    (absent : ObjectKey → Charge) (k : ObjectKey) (hr : R.contains k = false)
    (hD : ∀ b, D k ≠ .bytes b) : keyHeld R owned D absent k = absent k := by
  rcases hDk : D k with _ | _ | _ | b
  · simp [keyHeld, hr, hDk]
  · simp [keyHeld, hr, hDk]
  · simp [keyHeld, hr, hDk]
  · exact absurd hDk (hD b)

theorem absentHeld_blob (asserted : List ObjectRef) (k : ObjectKey) (hb : k.space = .blob) :
    absentHeld asserted k = sourceHeld (DevBudget.assertedMax asserted k) := by
  simp [absentHeld, hb]

theorem absentHeld_record (asserted : List ObjectRef) (k : ObjectKey) (hb : k.space ≠ .blob) :
    absentHeld asserted k = {} := by
  simp [absentHeld, hb]

/-- F's per-key source ≤ the carry's. -/
theorem src_le_keyHeld (R owned : Std.HashSet ObjectKey) (D : ObjectObservations)
    (k : ObjectKey) : srcOf R D owned k ≤ (keyHeld R owned D (fun _ => {}) k).bytes := by
  unfold srcOf keyHeld
  by_cases hr : R.contains k = true
  · simp [hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    unfold DevBudget.ownedSource
    rcases hD : D k with _ | _ | _ | b
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · dsimp only
      by_cases cond : (k.space == .blob && !owned.contains k) = true
      · simp [cond]
      · simp only [cond, Bool.false_eq_true, ↓reduceIte, sourceHeld_bytes]
        omega

/-- `admissionBytes`' per-key source term. -/
def admSrc (R owned : Std.HashSet ObjectKey) (V : ObjectObservations)
    (asserted : List ObjectRef) (k : ObjectKey) : Nat :=
  if R.contains k then 0 else
    match V k with
    | .bytes _ => DevBudget.ownedSource V owned k
    | _ => if k.space == .blob then DevBudget.assertedMax asserted k else 0

/-- A's per-key source ≤ the certified carry's. -/
theorem admSrc_le_keyHeld (R owned : Std.HashSet ObjectKey) (V : ObjectObservations)
    (asserted : List ObjectRef) (k : ObjectKey) :
    admSrc R owned V asserted k ≤ (keyHeld R owned V (absentHeld asserted) k).bytes := by
  unfold admSrc keyHeld
  by_cases hr : R.contains k = true
  · simp [hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    rcases hV : V k with _ | _ | _ | b
    all_goals try
      (dsimp only
       by_cases hb : (k.space == .blob) = true <;>
         simp [absentHeld, hb, sourceHeld_bytes] <;> omega)
    dsimp only
    unfold DevBudget.ownedSource
    rw [hV]
    dsimp only
    by_cases cond : (k.space == .blob && !owned.contains k) = true
    · simp [cond]
    · simp only [cond, Bool.false_eq_true, ↓reduceIte, sourceHeld_bytes]
      omega

/-- The carry only grows with the owned set. -/
theorem keyHeld_mono (R owned owned' : Std.HashSet ObjectKey) (D : ObjectObservations)
    (absent : ObjectKey → Charge) (k : ObjectKey)
    (h : owned.contains k = true → owned'.contains k = true) :
    (keyHeld R owned D absent k).bytes ≤ (keyHeld R owned' D absent k).bytes := by
  unfold keyHeld
  by_cases hr : R.contains k = true
  · simp [hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    rcases hD : D k with _ | _ | _ | b
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · dsimp only
      by_cases hb : k.space = .blob
      · cases ho : owned.contains k with
        | true => simp [hb, h ho]
        | false => simp [hb]
      · simp [hb]

/-- `source_le` (C3b) for the carry: a drain key's held source ≤ the admitted key's. -/
theorem keyHeld_le (R R' : Std.HashSet ObjectKey)
    (hR : ∀ k, R.contains k = true → R'.contains k = true) (D V : ObjectObservations)
    (k : ObjectKey) (hk : V k = .missing ∨ D k = V k ∨ D k = .missing)
    (present : V k ≠ .missing ∨ k.space = .blob) (ownedF ownedA : Std.HashSet ObjectKey)
    (assertedV : List ObjectRef)
    (hown : ownedF.contains k = true →
      ∃ r ∈ assertedV, objectKey r = k ∧ DevBudget.storedLength D k = r.bytes)
    (hownA : ∀ r ∈ assertedV, objectKey r = k → DevBudget.storedLength V k = r.bytes →
      ownedA.contains k = true) :
    (keyHeld R' ownedF D (fun _ => {}) k).bytes ≤
      (keyHeld R ownedA V (absentHeld assertedV) k).bytes := by
  unfold keyHeld
  by_cases hr : R.contains k = true
  · simp [hR k hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    by_cases hr' : R'.contains k = true
    · simp [hr']
    · simp only [hr', Bool.false_eq_true, ↓reduceIte]
      rcases hD : D k with _ | _ | _ | b
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · dsimp only
        by_cases cond : (k.space == .blob && !ownedF.contains k) = true
        · simp [cond]
        · simp only [cond, Bool.false_eq_true, ↓reduceIte]
          have hlD : DevBudget.storedLength D k = b.size := by
            simp [DevBudget.storedLength, hD]
          rcases hk with hV | hV | hV
          · have hb : k.space = .blob := present.resolve_left (by rw [hV]; simp)
            have hof : ownedF.contains k = true := by
              cases h : ownedF.contains k <;> simp_all
            obtain ⟨r, hr, hrk, hl⟩ := hown hof
            have hmax := le_assertedMax assertedV r k hr hrk
            simp only [hV, absentHeld, hb, beq_self_eq_true, ↓reduceIte, sourceHeld_bytes]
            omega
          · rw [hD] at hV
            rw [← hV]
            dsimp only
            by_cases hb : k.space = .blob
            · have hof : ownedF.contains k = true := by
                cases h : ownedF.contains k <;> simp_all
              obtain ⟨r, hr, hrk, hl⟩ := hown hof
              have hlV : DevBudget.storedLength V k = r.bytes := by
                simp only [DevBudget.storedLength, ← hV]
                omega
              have := hownA r hr hrk hlV
              simp [this]
            · simp [hb]
          · rw [hD] at hV
            cases hV

/-! ### (2) The guards ≤ the carry -/

theorem batchCarry_bytes (R : Std.HashSet ObjectKey) (D : ObjectObservations) (header : Value)
    (cs : List Value) :
    (batchCarry R D header cs).bytes = (frameWrappers + valueHeld header).bytes +
      ((dedupKeys (cs.map (DevBudget.keysOver sha256 D))).map fun k =>
        (keyHeld R (ownedSet sha256 D cs) D (fun _ => {}) k).bytes).sum +
      128 * (dedupKeys (cs.map (DevBudget.keysOver sha256 D))).length := by
  unfold batchCarry
  simp only [List.map_map, add_bytes, times_bytes, sum_map_bytes]
  rw [Nat.mul_comm]
  rfl

/-- F ≤ the batch carry + F's decoded copies. -/
theorem charged_le_carry (R : Std.HashSet ObjectKey) (D : ObjectObservations) (header : Value)
    (cs : List Value) :
    DevBudget.chargedBytes sha256 R D ⟨header, []⟩ cs ≤
      (batchCarry R D header cs).bytes + (cs.map (decOf sha256 D)).sum := by
  rw [chargedBytes_eq, batchCarry_bytes]
  have h₁ : Fvapi.Store.DevBudget.valueBytes header ≤ (valueHeld header).bytes :=
    valueBytes_le header
  have h₂ := FvapiProof.Store.CostGuard.sum_map_le (srcOf R D (ownedSet sha256 D cs))
    (fun k => (keyHeld R (ownedSet sha256 D cs) D (fun _ => {}) k).bytes)
    (dedupKeys (cs.map (DevBudget.keysOver sha256 D)))
    (fun k _ => src_le_keyHeld R (ownedSet sha256 D cs) D k)
  simp only [add_bytes]
  omega

/-- `admissionBytes`' asserted references of `c` over the analysis keys. -/
def assertedA (V : ObjectObservations) (c : Value) (keys : List ObjectKey) : List ObjectRef :=
  references c ++ (keys.map (DevBudget.recordView V)).flatMap Prod.snd

/-- `admissionBytes`' owned set. -/
def ownedA (V : ObjectObservations) (c : Value) (keys : List ObjectKey) :
    Std.HashSet ObjectKey :=
  Std.HashSet.ofList (DevBudget.ownedKeys V keys (assertedA V c keys))

theorem ticketCarry_eq (R : Std.HashSet ObjectKey) (V : ObjectObservations) (header c : Value)
    (keys : List ObjectKey) (hk : DevBudget.admissionKeys sha256 V c = some keys) :
    ticketCarry R V header c = some (frameWrappers + valueHeld header +
      sum (keys.map (keyHeld R (ownedA V c keys) V (absentHeld (assertedA V c keys)))) +
      times keys.length refCharge) := by
  unfold ticketCarry
  rw [hk]
  rfl

theorem admissionBytes_eq (R : Std.HashSet ObjectKey) (V : ObjectObservations)
    (header c : Value) (keys : List ObjectKey)
    (hk : DevBudget.admissionKeys sha256 V c = some keys) :
    DevBudget.admissionBytes sha256 R V ⟨header, []⟩ c = some
      (Fvapi.Store.DevBudget.valueBytes header +
      (keys.map (admSrc R (ownedA V c keys) V (assertedA V c keys))).sum +
      ((keys.map (DevBudget.recordView V)).map Prod.fst).sum + 128 * keys.length) := by
  unfold DevBudget.admissionBytes
  rw [hk]
  simp only [bind, Option.bind, pure, List.map_nil, List.sum_nil, Nat.add_zero]
  rw [FvapiProof.Store.CostGuard.foldl_add, Nat.zero_add]
  rfl

theorem ticketCarry_isSome (R : Std.HashSet ObjectKey) (V : ObjectObservations)
    (header c : Value) :
    (ticketCarry R V header c).isSome = (DevBudget.admissionBytes sha256 R V ⟨header, []⟩
      c).isSome := by
  unfold ticketCarry DevBudget.admissionBytes
  cases DevBudget.admissionKeys sha256 V c <;> rfl

theorem ticketCarry_some {R : Std.HashSet ObjectKey} {V : ObjectObservations} {header c : Value}
    {a : Nat} (h : DevBudget.admissionBytes sha256 R V ⟨header, []⟩ c = some a) :
    ∃ μ, ticketCarry R V header c = some μ := by
  have hs := ticketCarry_isSome R V header c
  rw [h, Option.isSome_some] at hs
  exact Option.isSome_iff_exists.mp hs

/-- A ≤ the certified carry + A's decoded views. -/
theorem admission_le_carry (R : Std.HashSet ObjectKey) (V : ObjectObservations)
    (header c : Value) (keys : List ObjectKey) (a : Nat) (μ : Charge)
    (hk : DevBudget.admissionKeys sha256 V c = some keys)
    (ha : DevBudget.admissionBytes sha256 R V ⟨header, []⟩ c = some a)
    (hμ : ticketCarry R V header c = some μ) :
    a ≤ μ.bytes + ((keys.map (DevBudget.recordView V)).map Prod.fst).sum := by
  rw [admissionBytes_eq R V header c keys hk, Option.some.injEq] at ha
  rw [ticketCarry_eq R V header c keys hk, Option.some.injEq] at hμ
  subst ha hμ
  simp only [add_bytes, times_bytes, sum_map_bytes, refCharge_bytes]
  have h₁ : Fvapi.Store.DevBudget.valueBytes header ≤ (valueHeld header).bytes :=
    valueBytes_le header
  have h₂ := FvapiProof.Store.CostGuard.sum_map_le
    (admSrc R (ownedA V c keys) V (assertedA V c keys))
    (fun k => (keyHeld R (ownedA V c keys) V (absentHeld (assertedA V c keys)) k).bytes) keys
    (fun k _ => admSrc_le_keyHeld R (ownedA V c keys) V (assertedA V c keys) k)
  omega

/-! ### (3) Composition: a drain's carry ≤ its tickets' certified carries -/

theorem ownedSet_single (D : ObjectObservations) (c : Value) :
    ownedSet sha256 D [c] = Std.HashSet.ofList (ownedOf sha256 D c) := by
  unfold ownedSet
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- Per command: the drain's carry for one admitted command ≤ its certified carry, over drain
observations agreeing with the admission view and a resident set that only grew. -/
theorem carry_le_ticket (R R' : Std.HashSet ObjectKey)
    (hR : ∀ k, R.contains k = true → R'.contains k = true) (D V : ObjectObservations)
    (agree : Agree D V) (header c : Value) (μ : Charge)
    (h : ticketCarry R V header c = some μ) :
    (batchCarry R' D header [c]).bytes ≤ μ.bytes := by
  rcases hk : DevBudget.admissionKeys sha256 V c with _ | keysV
  · unfold ticketCarry at h
    rw [hk] at h
    cases h
  rw [ticketCarry_eq R V header c keysV hk, Option.some.injEq] at h
  subst h
  obtain ⟨hsub, present, _⟩ := admissionKeys_facts D V agree c keysV hk
  obtain ⟨nodupF, memF⟩ := dedup_reverse ([c].map (DevBudget.keysOver sha256 D)).flatten
  have subF : ∀ k ∈ dedupKeys ([c].map (DevBudget.keysOver sha256 D)), k ∈ keysV := fun k hk => by
    unfold dedupKeys at hk
    rw [memF k] at hk
    exact hsub k (by simpa using hk)
  have hasserted := asserted_sub D V agree c keysV hsub present
  have hkey : ∀ k ∈ dedupKeys ([c].map (DevBudget.keysOver sha256 D)),
      (keyHeld R' (ownedSet sha256 D [c]) D (fun _ => {}) k).bytes ≤
        (keyHeld R (ownedA V c keysV) V (absentHeld (assertedA V c keysV)) k).bytes := by
    intro k hk
    refine keyHeld_le R R' hR D V k (agree k) (present k (subF k hk)) _ _ _ (fun hc => ?_)
      (fun r hr hrk hl => ?_)
    · rw [ownedSet_single, Std.HashSet.contains_ofList, List.contains_iff_mem] at hc
      obtain ⟨r, hr, hrk, _, hl⟩ := (mem_ownedKeys _ _ _ _).mp hc
      exact ⟨r, hasserted r hr, hrk, hl⟩
    · unfold ownedA
      rw [Std.HashSet.contains_ofList, List.contains_iff_mem, mem_ownedKeys]
      exact ⟨r, hr, hrk, subF k hk, hl⟩
  have hsrc := Nat.le_trans (FvapiProof.Store.CostGuard.sum_map_le _ _ _ hkey)
    (FvapiProof.Store.CostGuard.sum_le_of_subset
      (fun k => (keyHeld R (ownedA V c keysV) V (absentHeld (assertedA V c keysV)) k).bytes)
      _ keysV nodupF subF)
  have hlen : (dedupKeys ([c].map (DevBudget.keysOver sha256 D))).length ≤ keysV.length :=
    List.Nodup.length_le_of_subset nodupF subF
  rw [batchCarry_bytes]
  simp only [add_bytes, times_bytes, sum_map_bytes, refCharge_bytes]
  omega

/-- A batch's carry ≤ the sum of its commands' single-command carries, given the batch frame part
≤ the commands' own frame parts. -/
theorem carry_le_sum (R : Std.HashSet ObjectKey) (D : ObjectObservations) (header : Value)
    (tickets : List (Value × Value))
    (hheader : (frameWrappers + valueHeld header).bytes ≤
      (tickets.map fun t => (frameWrappers + valueHeld t.1).bytes).sum) :
    (batchCarry R D header (tickets.map Prod.snd)).bytes ≤
      (tickets.map fun t => (batchCarry R D t.1 [t.2]).bytes).sum := by
  rw [batchCarry_bytes]
  simp only [batchCarry_bytes]
  rw [sum_map_add3]
  obtain ⟨nodupU, memU⟩ := dedup_reverse ((tickets.map Prod.snd).map
    (DevBudget.keysOver sha256 D)).flatten
  have hdc := double_count
    (fun k => (keyHeld R (ownedSet sha256 D (tickets.map Prod.snd)) D (fun _ => {}) k).bytes)
    (fun t k => (keyHeld R (ownedSet sha256 D [t.2]) D (fun _ => {}) k).bytes)
    (fun t => DevBudget.keysOver sha256 D t.2) tickets
    (dedupKeys ((tickets.map Prod.snd).map (DevBudget.keysOver sha256 D))) nodupU (fun k hk => by
      unfold dedupKeys at hk
      rw [memU k] at hk
      simp only [List.mem_flatten, List.mem_map, List.map_map] at hk
      obtain ⟨_, ⟨t, ht, rfl⟩, hkt⟩ := hk
      by_cases ho : (ownedSet sha256 D (tickets.map Prod.snd)).contains k = true
      · unfold ownedSet at ho
        rw [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap] at ho
        obtain ⟨x, hx, hko⟩ := ho
        rw [List.map_map] at hx
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hx
        have hko' : k ∈ ownedOf sha256 D t'.2 := hko
        obtain ⟨_, _, _, hk', _⟩ := (mem_ownedKeys _ _ _ _).mp hko'
        refine ⟨t', ht', hk', keyHeld_mono R _ _ D _ k (fun _ => ?_)⟩
        rw [ownedSet_single, Std.HashSet.contains_ofList, List.contains_iff_mem]
        exact hko'
      · exact ⟨t, ht, hkt, keyHeld_mono R _ _ D _ k (fun h => absurd h ho)⟩)
  have hsub : (tickets.map fun t => ((DevBudget.keysOver sha256 D t.2).map fun k =>
      (keyHeld R (ownedSet sha256 D [t.2]) D (fun _ => {}) k).bytes).sum).sum ≤
      (tickets.map fun t => ((dedupKeys ([t.2].map (DevBudget.keysOver sha256 D))).map fun k =>
        (keyHeld R (ownedSet sha256 D [t.2]) D (fun _ => {}) k).bytes).sum).sum :=
    FvapiProof.Store.CostGuard.sum_map_le _ _ tickets (fun t _ =>
      FvapiProof.Store.CostGuard.sum_le_of_subset _ _ _ (keysOver_nodup D t.2) (fun x hx => by
        unfold dedupKeys
        rw [(dedup_reverse _).2 x]
        simpa using hx))
  have hsrc := Nat.le_trans hdc hsub
  have hlen : (dedupKeys ((tickets.map Prod.snd).map (DevBudget.keysOver sha256 D))).length ≤
      (tickets.map fun t => (dedupKeys ([t.2].map (DevBudget.keysOver sha256 D))).length).sum := by
    have h₁ := List.Nodup.length_le_of_subset nodupU (fun x hx => (memU x).mp hx)
    refine Nat.le_trans h₁ ?_
    rw [List.length_flatten, List.map_map, List.map_map]
    refine FvapiProof.Store.CostGuard.sum_map_le _ _ _ (fun t _ => ?_)
    refine List.Nodup.length_le_of_subset (keysOver_nodup D t.2) (fun x hx => ?_)
    unfold dedupKeys
    rw [(dedup_reverse _).2 x]
    simpa using hx
  have hmul := sum_map_mul 128
    (fun t : Value × Value => (dedupKeys ([t.2].map (DevBudget.keysOver sha256 D))).length) tickets
  omega

/-- The drain composition (`drain_charge_le` for the carry): a drain batch over admitted tickets
— each certified at enqueue over its admission view — carries at most Σ the certified carries,
given drain observations agreeing with every view, a resident set that only grew and the batch
frame part within the tickets' frame parts. -/
theorem drain_carry_le (R' : Std.HashSet ObjectKey) (D : ObjectObservations) (header : Value)
    (tickets : List (Std.HashSet ObjectKey × ObjectObservations × Value × Value × Nat))
    (hadm : ∀ t ∈ tickets,
      DevBudget.admissionBytes sha256 t.1 t.2.1 ⟨t.2.2.1, []⟩ t.2.2.2.1 = some t.2.2.2.2)
    (hagree : ∀ t ∈ tickets, Agree D t.2.1)
    (hres : ∀ t ∈ tickets, ∀ k, t.1.contains k = true → R'.contains k = true)
    (hheader : (frameWrappers + valueHeld header).bytes ≤
      (tickets.map fun t => (frameWrappers + valueHeld t.2.2.1).bytes).sum) :
    (batchCarry R' D header (tickets.map fun t => t.2.2.2.1)).bytes ≤
      (tickets.map fun t => ((ticketCarry t.1 t.2.1 t.2.2.1 t.2.2.2.1).getD {}).bytes).sum := by
  have h := carry_le_sum R' D header (tickets.map fun t => (t.2.2.1, t.2.2.2.1))
    (by simpa only [List.map_map, Function.comp_def] using hheader)
  simp only [List.map_map, Function.comp_def] at h
  refine Nat.le_trans h (FvapiProof.Store.CostGuard.sum_map_le _ _ tickets (fun t ht => ?_))
  obtain ⟨μ, hμ⟩ := ticketCarry_some (hadm t ht)
  rw [hμ, Option.getD_some]
  exact carry_le_ticket t.1 R' (hres t ht) D t.2.1 (hagree t ht) t.2.2.1 t.2.2.2.1 μ hμ

/-- C3c's queue form: tickets admitted behind a waiting ticket (`queued`) or as head over
`selected` (`hhead`) ⇒ the drain carry with resident set `ofList selected` ≤ Σ certified. -/
theorem drain_carry_le_queue (selected : List ObjectKey) (D : ObjectObservations)
    (header : Value)
    (tickets : List (Bool × List ObjectKey × ObjectObservations × Value × Value × Nat))
    (hadm : ∀ t ∈ tickets, DevBudget.admissionBytes sha256 (DevBudget.admissionResident t.1 t.2.1)
      t.2.2.1 ⟨t.2.2.2.1, []⟩ t.2.2.2.2.1 = some t.2.2.2.2.2)
    (hagree : ∀ t ∈ tickets, Agree D t.2.2.1)
    (hhead : ∀ t ∈ tickets, t.1 = false → t.2.1 = selected)
    (hheader : (frameWrappers + valueHeld header).bytes ≤
      (tickets.map fun t => (frameWrappers + valueHeld t.2.2.2.1).bytes).sum) :
    (batchCarry (Std.HashSet.ofList selected) D header (tickets.map fun t => t.2.2.2.2.1)).bytes ≤
      (tickets.map fun t => ((ticketCarry (DevBudget.admissionResident t.1 t.2.1) t.2.2.1
        t.2.2.2.1 t.2.2.2.2.1).getD {}).bytes).sum := by
  have h := drain_carry_le (Std.HashSet.ofList selected) D header
    (tickets.map fun t => (DevBudget.admissionResident t.1 t.2.1, t.2.2))
    (by
      intro u hu
      rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
      exact hadm t ht)
    (by
      intro u hu
      rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
      exact hagree t ht)
    (by
      intro u hu
      rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
      refine FvapiProof.Store.AdmissionResident.admissionResident_sub t.1 t.2.1 _
        (fun hq k hk => ?_)
      rw [hhead t ht hq] at hk
      exact hk)
    (by simpa only [List.map_map, Function.comp_def] using hheader)
  simpa only [List.map_map, Function.comp_def] using h

end FvapiProof.Store.CostCarry
