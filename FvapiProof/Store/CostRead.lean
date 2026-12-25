import FvapiProof.Store.CostPrint

/-! E-A40 slice 2a (iv): a record read's charge fits `recordReadBound`: the input copy, the
decoder (its linear bound is a premise here), `print`, the envelope + payload schemas (one field
loop over the envelope with the payload schema in its slot), the header lookups + `requires`
lists (≤ 32 by the envelope schema), the local rule per kind. -/

namespace FvapiProof.Store.CostRead

open Fvapi.Json FvapiSpec.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.Cost FvapiProof.Store.CostJson FvapiProof.Store.CostGraph
open FvapiProof.Store.CostBound FvapiProof.Store.CostPrint

/-! ### Header -/

theorem memberCharge_le (v : Value) (name : String) : memberCharge v name ≤ box1 := by
  unfold memberCharge
  split
  · exact le_rfl' _
  · exact empty_le _

theorem kindOfNameCharge_le (s : String) : kindOfNameCharge s ≤ box1 := by
  unfold kindOfNameCharge
  split
  · exact le_rfl' _
  · exact empty_le _

theorem arrayPushes_mono : ∀ (acc : Acc) (k m : Nat), k ≤ m →
    (arrayPushes acc k).1 ≤ (arrayPushes acc m).1
  | _, 0, _, _ => empty_le _
  | _, _ + 1, 0, h => absurd h (by omega)
  | acc, k + 1, m + 1, h => by
    simp only [arrayPushes]
    exact add_le_add' (le_rfl' _) (arrayPushes_mono _ k m (by omega))

theorem stringList_length_le (xs : List Value) : (stringList xs).length ≤ xs.length := by
  unfold stringList
  exact List.length_filterMap_le _ _

/-- A `requires` list of at most 32 entries. -/
theorem stringListCharge_le (xs : List Value) (h : (stringList xs).length ≤ 32) :
    stringListCharge xs ≤ stringListCharge (List.replicate 32 (.str "")) := by
  have h32 : (stringList (List.replicate 32 (Value.str ""))).length = 32 := by decide
  unfold stringListCharge
  simp only [h32]
  exact add_le_add' (arrayPushes_mono _ _ _ h) (times_le_times h _)

/-- The envelope, spelled out (`req` is private to `Payloads`). -/
theorem envelope_eq (p : Schema) : envelopeSchema p = .record [("format", true, .scalar .label),
    ("kind", true, .scalar .ident), ("version", true, .scalar .positive),
    ("requires", true, .array 0 32 (.scalar .ident)), ("payload", true, p)] := rfl

/-- A valid envelope's `requires` holds at most 32 values. -/
theorem requires_le {v : Value} {p : Schema} (h : Denotes (envelopeSchema p) v) :
    (stringList (arrayAt v "requires")).length ≤ 32 := by
  rw [envelope_eq] at h
  cases v with
  | obj ms =>
    simp only [Denotes, FieldsDenote] at h
    obtain ⟨_, _, _, _, _, hreq, _⟩ := h
    have key : ∀ c, member (.obj ms) "requires" = some c →
        Denotes (.array 0 32 (.scalar .ident)) c →
        (stringList (arrayAt (.obj ms) "requires")).length ≤ 32 := by
      intro c hc hd
      cases c with
      | arr xs =>
        simp only [Denotes] at hd
        have : arrayAt (.obj ms) "requires" = xs := by simp [arrayAt, hc]
        rw [this]
        exact Nat.le_trans (stringList_length_le xs) hd.2.1
      | _ => simp only [Denotes] at hd
    split at hreq
    · simp at hreq
    · next c hc => exact key c hc hreq
  | _ => simp only [Denotes] at h

/-- `decodePayload`'s lookups + its `requires` list + (on success) the admissibility check. -/
theorem decodePayload_le (kind : Kind) (v : Value)
    (hreq : (stringList (arrayAt v "requires")).length ≤ 32) :
    decodePayloadCharge payloadAdmissibleCharge kind v ≤
      lookups 7 + stringListCharge (List.replicate 32 (.str "")) +
        payloadAdmissibleCharge kind (field v "payload") := by
  have hsl := stringListCharge_le _ hreq
  have hk := kindOfNameCharge_le (textAt v "kind")
  have hf := memberCharge_le v "format"
  have hkd := memberCharge_le v "kind"
  have hv := memberCharge_le v "version"
  have hr := memberCharge_le v "requires"
  have hp := memberCharge_le v "payload"
  unfold decodePayloadCharge
  repeat' split
  all_goals
    simp only [le_def, add_objects, add_others, add_bytes, times_objects, times_others,
      times_bytes, box1_objects, box1_others, box1_bytes, lookups] at *
    omega

/-! ### Envelope + payload: one field loop -/

/-- The envelope's fields with `p` in the payload slot. -/
def envFields (p : Schema) : List Field := [("format", true, .scalar .label),
  ("kind", true, .scalar .ident), ("version", true, .scalar .positive),
  ("requires", true, .array 0 32 (.scalar .ident)), ("payload", true, p)]

theorem fieldsAll_append (v : Value) : ∀ (as bs : List Field),
    fieldsAll v (as ++ bs) = fieldsAll v as + fieldsAll v bs
  | [], bs => (empty_add' _).symm
  | a :: as, bs => by
    rw [List.cons_append, fieldsAll_cons, fieldsAll_cons v a as, fieldsAll_append v as bs,
      add_assoc']

theorem payload_null (k : Kind) : denotesCharge (payloadSchema k) .null = {} := by
  cases k <;> rfl

theorem nat_le_sum_of_mem {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ xs.sum
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | later
    · omega
    · have := nat_le_sum_of_mem later
      omega

/-- A member's value prints within its object. -/
theorem member_length_le {ms : List (String × Value)} {name : String} {c : Value}
    (h : member (.obj ms) name = some c) : (canonical c).length ≤ (canonical (.obj ms)).length := by
  have hmem := member_mem h
  have htotal := members_cost_le ms
  have hone : FvapiProof.Store.Formats.memberCost (name, c) + 1 ≤
      (ms.map fun m => FvapiProof.Store.Formats.memberCost m + 1).sum :=
    nat_le_sum_of_mem (List.mem_map.mpr ⟨(name, c), hmem, rfl⟩)
  have hmc : (canonical c).length ≤ FvapiProof.Store.Formats.memberCost (name, c) := by
    show (canonical c).length ≤ (strText name).length + 1 + (canonical c).length
    omega
  omega

theorem envelope_combined (k : Kind) (v : Value) :
    denotesCharge (envelopeSchema .object) v + denotesCharge (payloadSchema k) (field v "payload")
      ≤ (schemaRate (envelopeSchema (payloadSchema k))).at (canonical v).length := by
  have hwf := wf_envelope k
  rw [envelope_eq] at hwf ⊢
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  cases v with
  | obj ms =>
    have hsplit : envFields (payloadSchema k) =
        (envFields .object).take 4 ++ [("payload", true, payloadSchema k)] := rfl
    have hsplit' : envFields .object = (envFields .object).take 4 ++ [("payload", true, .object)] :=
      rfl
    have hall : denotesCharge (.record (envFields .object)) (.obj ms) +
        denotesCharge (payloadSchema k) (field (.obj ms) "payload") ≤
        fieldsAll (.obj ms) (envFields (payloadSchema k)) := by
      show fieldsCharge (envFields .object) (.obj ms) + _ ≤ _
      refine le_trans' (add_le_add' (fieldsCharge_le_all _ _) (le_rfl' _)) ?_
      rw [hsplit', hsplit, fieldsAll_append, fieldsAll_append, add_assoc']
      refine add_le_add' (le_rfl' _) ?_
      simp only [fieldsAll, field]
      cases hm : member (.obj ms) "payload" with
      | none =>
        simp only [Option.getD_none, payload_null]
        exact empty_le _
      | some c =>
        simp only [Option.getD_some]
        show box1 + {} + {} + denotesCharge (payloadSchema k) c ≤
          box1 + denotesCharge (payloadSchema k) c + {}
        rw [add_empty', add_empty', add_empty']
        exact le_rfl' _
    refine le_trans' hall (le_at ?_)
    show times scale _ ≤ times _ (fieldsPer 5 (envFields (payloadSchema k))) + times scale {}
    have h0 : times scale ({} : Charge) = {} := rfl
    rw [h0, add_empty']
    have hP : ∀ g ∈ envFields (payloadSchema k),
        fieldCoef g ≤ fieldsPer 5 (envFields (payloadSchema k)) :=
      fun g hg => fieldCoef_le_fieldsPer 5 _ g (by
        rw [show (envFields (payloadSchema k)).take 5 = envFields (payloadSchema k) from rfl]
        exact hg)
    have hih : ∀ g ∈ envFields (payloadSchema k), ∀ w,
        Fits (schemaRate g.2.2) (canonical w).length (denotesCharge g.2.2 w) :=
      fun g hg w => schema_fits g.2.2 (fieldsWf_mem hwf.2 hg) w
    have hcost := fieldCost_sum_le ms (envFields (payloadSchema k)) hwf.1
    exact le_trans' (fieldsAll_fits _ _ _ hP hih) (times_le_times (by omega) _)
  | _ =>
    simp only [field, member, Option.getD_none, payload_null]
    exact empty_le _

/-- A valid envelope holds its payload member. -/
theorem payload_present {v : Value} {p : Schema} (h : Denotes (envelopeSchema p) v) :
    ∃ ms c, v = .obj ms ∧ member v "payload" = some c := by
  rw [envelope_eq] at h
  cases v with
  | obj ms =>
    simp only [Denotes, FieldsDenote] at h
    obtain ⟨_, _, _, _, _, _, hpay, _⟩ := h
    split at hpay
    · simp at hpay
    · next c hc => exact ⟨ms, c, rfl, hc⟩
  | _ => simp only [Denotes] at h

/-- After a successful decode: `GenericValue` (print, envelope, `requires`) + `decodePayload`. -/
theorem generic_payload_le (kind : Kind) (bytes : List UInt8) (value : Value)
    (hv : decode bytes.toByteArray = .ok value)
    (hloc : ∀ p : Value, Denotes (payloadSchema kind) p → (canonical p).length ≤ bytes.length →
      payloadLocalCharge kind p ≤ localBound kind bytes.length) :
    genericValueCharge bytes value +
        (if GenericValue bytes value then decodePayloadCharge payloadAdmissibleCharge kind value
          else {}) ≤
      printBound bytes.length + (schemaRate (envelopeSchema (payloadSchema kind))).at bytes.length +
        headerBound + localBound kind bytes.length := by
  have hp := print_le hv
  rw [List.size_toByteArray] at hp
  unfold genericValueCharge
  by_cases hP : bytes = (print value).data.toList
  · have hcan : (print value).data.toList = canonical value := FvapiProof.Json.print_exact value
    have hlen : (canonical value).length = bytes.length := by rw [hP, hcan]
    have hS := envelope_combined kind value
    rw [hlen] at hS
    have hne : ¬ bytes ≠ (print value).data.toList := fun h => h hP
    simp only [hne, ↓reduceIte]
    by_cases henv : Denotes (envelopeSchema .object) value
    · have hreq := requires_le henv
      have hR : memberCharge value "requires" + stringListCharge (arrayAt value "requires") +
          pairwiseCharge (stringList (arrayAt value "requires")).length ≤
          box1 + stringListCharge (List.replicate 32 (.str "")) + pairwiseCharge 32 :=
        add_le_add' (add_le_add' (memberCharge_le _ _) (stringListCharge_le _ hreq))
          (times_le_times hreq _)
      have hnenv : ¬ ¬ Denotes (envelopeSchema .object) value := fun h => h henv
      simp only [hnenv, ↓reduceIte]
      obtain ⟨ms, c, rfl, hc⟩ := payload_present henv
      have hfield : field (.obj ms) "payload" = c := by simp [field, hc]
      have hclen : (canonical c).length ≤ bytes.length := by
        have := member_length_le hc
        omega
      have hPA : payloadAdmissibleCharge kind (field (.obj ms) "payload") ≤
          denotesCharge (payloadSchema kind) (field (.obj ms) "payload") +
            localBound kind bytes.length := by
        unfold payloadAdmissibleCharge
        refine add_le_add' (le_rfl' _) ?_
        split
        · next hdp => exact hloc _ hdp (by rw [hfield]; exact hclen)
        · exact empty_le _
      by_cases hG : GenericValue bytes (.obj ms)
      · simp only [hG, ↓reduceIte]
        have hDP := decodePayload_le kind (.obj ms) hreq
        simp only [headerBound, lookups, le_def, add_objects, add_others, add_bytes,
          times_objects, times_others, times_bytes, box1_objects, box1_others,
          box1_bytes] at hp hS hR hDP hPA ⊢
        omega
      · simp only [hG, ↓reduceIte]
        simp only [headerBound, lookups, le_def, add_objects, add_others, add_bytes,
          times_objects, times_others, times_bytes, box1_objects, box1_others,
          box1_bytes] at hp hS hR ⊢
        omega
    · have hG : ¬ GenericValue bytes value := fun h => henv h.2.1
      simp only [henv, not_false_eq_true, ↓reduceIte, hG]
      simp only [headerBound, lookups, le_def, add_objects, add_others, add_bytes,
        times_objects, times_others, times_bytes] at hp hS ⊢
      omega
  · have hG : ¬ GenericValue bytes value := fun h => hP h.1
    simp only [ne_eq, hP, not_false_eq_true, ↓reduceIte, hG]
    simp only [headerBound, lookups, le_def, add_objects, add_others, add_bytes,
      times_objects, times_others, times_bytes] at hp ⊢
    omega

/-- A record's decode: copy, decoder (premise `hdec`), then `generic_payload_le`. -/
theorem decodeRecord_le (hdec : ∀ b : ByteArray, decodeCharge b ≤ decodeRate.at b.size)
    (kind : Kind) (bytes : List UInt8)
    (hloc : ∀ p : Value, Denotes (payloadSchema kind) p → (canonical p).length ≤ bytes.length →
      payloadLocalCharge kind p ≤ localBound kind bytes.length) :
    decodeRecordCharge payloadAdmissibleCharge kind bytes ≤
      toByteArrayCharge bytes.length + decodeRate.at bytes.length + printBound bytes.length +
        (schemaRate (envelopeSchema (payloadSchema kind))).at bytes.length + headerBound +
        localBound kind bytes.length := by
  have hd := hdec bytes.toByteArray
  rw [List.size_toByteArray] at hd
  unfold decodeRecordCharge
  dsimp only
  split
  · calc _ ≤ toByteArrayCharge bytes.length + decodeRate.at bytes.length +
          (printBound bytes.length +
            (schemaRate (envelopeSchema (payloadSchema kind))).at bytes.length + headerBound +
            localBound kind bytes.length) :=
          add_le_add' (add_le_add' (le_rfl' _) hd) (empty_le _)
      _ = _ := by ac_rfl
  · next value hv =>
    calc _ ≤ toByteArrayCharge bytes.length + decodeRate.at bytes.length +
          (printBound bytes.length +
            (schemaRate (envelopeSchema (payloadSchema kind))).at bytes.length + headerBound +
            localBound kind bytes.length) :=
          add_le_add' (add_le_add' (le_rfl' _) hd) (generic_payload_le kind bytes value hv hloc)
      _ = _ := by ac_rfl

/-! ### Local rules: counted arrays -/

def recordFields : Schema → List Field
  | .record fs => fs
  | _ => []

/-- The first field named `name`: (required, schema). -/
def lookupField (name : String) : List Field → Option (Bool × Schema)
  | [] => none
  | (n, b, s) :: fs => if n == name then some (b, s) else lookupField name fs

theorem fieldsDenote_lookup {v : Value} : ∀ {fs : List Field} {name : String} {s : Schema},
    lookupField name fs = some (true, s) → FieldsDenote fs v →
    ∃ c, member v name = some c ∧ Denotes s c
  | [], _, _, h, _ => by simp [lookupField] at h
  | (n, b, s') :: fs, name, s, h, hd => by
    simp only [lookupField] at h
    simp only [FieldsDenote] at hd
    split at h
    · next hn =>
      simp only [beq_iff_eq] at hn
      subst hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      split at hd
      · simp at hd
      · next c hc => exact ⟨c, hc, hd.1⟩
    · exact fieldsDenote_lookup h hd.2

/-- A required counted array of a valid record: at most `hi` items, each valid, each ≥ its
schema's minimum + a separator, all inside the record's bytes. -/
theorem counted {fs : List Field} {ms : List (String × Value)} {name : String}
    {lo hi : Nat} {item : Schema} (hlook : lookupField name fs = some (true, .array lo hi item))
    (hd : Denotes (.record fs) (.obj ms)) (hwf : wf item = true) :
    (arrayAt (.obj ms) name).length ≤ hi ∧
      (∀ x ∈ arrayAt (.obj ms) name, Denotes item x) ∧
      ((arrayAt (.obj ms) name).map fun x => (canonical x).length + 1).sum + 1 ≤
        (canonical (.obj ms)).length ∧
      (arrayAt (.obj ms) name).length * (minValid item + 1) ≤
        ((arrayAt (.obj ms) name).map fun x => (canonical x).length + 1).sum := by
  simp only [Denotes] at hd
  obtain ⟨c, hc, hcd⟩ := fieldsDenote_lookup hlook hd.2.2
  cases c with
  | arr xs =>
    simp only [Denotes] at hcd
    have harr : arrayAt (.obj ms) name = xs := by simp [arrayAt, hc]
    rw [harr]
    have hlen := arr_length xs
    have hmem := member_length_le hc
    refine ⟨hcd.2.1, hcd.2.2, by omega, ?_⟩
    have hmin : ∀ x ∈ xs, minValid item ≤ (canonical x).length :=
      fun x hx => minValid_le splitFacts item hwf x (hcd.2.2 x hx)
    clear hcd hlen hmem harr hc
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h1 := hmin x List.mem_cons_self
      have h2 := ih (fun y hy => hmin y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
      omega
  | _ => simp only [Denotes] at hcd

theorem tri_mono {t t' : Nat} (h : t ≤ t') : t * (t - 1) / 2 ≤ t' * (t' - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem targets_mono {t t' : Nat} (h : t ≤ t') :
    lookups 1 + pairwiseCharge t + times (t * (t - 1) / 2) (lookups 8 + times 8 cell) ≤
      lookups 1 + pairwiseCharge t' + times (t' * (t' - 1) / 2) (lookups 8 + times 8 cell) :=
  add_le_add' (add_le_add' (le_rfl' _) (times_le_times h _)) (times_le_times (tri_mono h) _)

theorem count_le_min {c hi n m : Nat} (hhi : c ≤ hi) (hn : c * (m + 1) ≤ n) :
    c ≤ Nat.min hi (n / (m + 1)) := by
  have : c ≤ n / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  exact Nat.le_min.mpr ⟨hhi, this⟩

/-- `targets` of a record of `targetsSchema` items inside `n` bytes. -/
theorem targetsLocal_le {fs : List Field} {ms : List (String × Value)} {n : Nat}
    (hlook : lookupField "targets" fs = some (true, targetsSchema))
    (hd : Denotes (.record fs) (.obj ms)) (hn : (canonical (.obj ms)).length ≤ n) :
    targetsLocalCharge (.obj ms) ≤ targetsBound n := by
  obtain ⟨hhi, _, hsum, hmin⟩ := counted hlook hd (by rfl)
  unfold targetsLocalCharge targetsBound
  exact targets_mono (count_le_min hhi (by omega))

theorem zipIdxCharge_mono {m k : Nat} (h : m ≤ k) : zipIdxCharge m ≤ zipIdxCharge k := by
  unfold zipIdxCharge
  refine add_le_add' (add_le_add' ?_ ?_) (times_le_times h _)
  · simp only [le_def, heap_objects, heap_others, heap_bytes]
    omega
  · split
    · exact empty_le _
    · have : ¬ k = 0 := by omega
      simp only [this, ↓reduceIte]
      exact le_rfl' _

theorem nodupCharge_mono {m k : Nat} (h : m ≤ k) : nodupCharge m ≤ nodupCharge k :=
  add_le_add' (le_rfl' _) (times_le_times h _)

/-- `scanAll f xs` against a rate: every item's base once. -/
theorem scanAll_fits (r : Rate) (f : Value → Charge) : ∀ xs : List Value,
    (∀ x ∈ xs, Fits r (canonical x).length (f x)) →
    Fits ⟨r.per, times xs.length r.base⟩ ((xs.map fun x => (canonical x).length + 1).sum)
      (payloadLocalCharge.scanAll f xs)
  | [], _ => fits_empty _ _
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := scanAll_fits r f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    show times scale (f x + payloadLocalCharge.scanAll f xs) ≤ _
    rw [times_add]
    have hx' : times scale (f x) ≤ times ((canonical x).length + 1) r.per + times scale r.base :=
      le_trans' hx (add_le_add' (times_le_times (by omega) _) (le_rfl' _))
    calc times scale (f x) + times scale (payloadLocalCharge.scanAll f xs)
        ≤ (times ((canonical x).length + 1) r.per + times scale r.base) +
            (times ((xs.map fun x => (canonical x).length + 1).sum) r.per +
              times scale (times xs.length r.base)) := add_le_add' hx' ih
      _ = times (((canonical x).length + 1) + (xs.map fun x => (canonical x).length + 1).sum)
              r.per + times scale (times (xs.length + 1) r.base) := by
          apply charge_ext <;>
            simp only [add_objects, add_others, add_bytes, times_objects, times_others,
              times_bytes, Nat.add_mul, Nat.mul_add, Nat.one_mul] <;> omega

/-- A scan inside `n` bytes over at most `k` items: the per-byte part at `n` + `k` bases. -/
theorem scanAll_le (r : Rate) (f : Value → Charge) (xs : List Value) {n k : Nat}
    (h : ∀ x ∈ xs, Fits r (canonical x).length (f x))
    (hn : (xs.map fun x => (canonical x).length + 1).sum ≤ n) (hk : xs.length ≤ k) :
    payloadLocalCharge.scanAll f xs ≤ (times n r.per).ceilDiv scale + times k r.base := by
  have hf := scanAll_fits r f xs h
  have hf' : Fits ⟨r.per, times k r.base⟩ n (payloadLocalCharge.scanAll f xs) :=
    le_trans' hf (add_le_add' (times_le_times hn _) (times_mono _ (times_le_times hk _)))
  exact le_at hf'

theorem refRate_eq (k : Kind) : schemaRate (refSchema k) = schemaRate (refSchema .answer) := by
  cases k <;> rfl

theorem fits_plus {r : Rate} {n : Nat} {c : Charge} (h : Fits r n c) (b : Charge) :
    Fits ⟨r.per, r.base + b⟩ n (c + b) := by
  show times scale (c + b) ≤ times n r.per + times scale (r.base + b)
  rw [times_add, times_add]
  calc times scale c + times scale b
      ≤ (times n r.per + times scale r.base) + times scale b := add_le_add' h (le_rfl' _)
    _ = _ := (add_assoc' _ _ _)

/-- Segment local rule: the authority scan + ordinals, or a typed-reference scan. -/
theorem segmentLocal_le (p : Value) (n : Nat) (hd : Denotes (payloadSchema .segment) p)
    (hn : (canonical p).length ≤ n) : payloadLocalCharge .segment p ≤ localBound .segment n := by
  cases p with
  | obj ms =>
    have hrec : payloadSchema .segment = .record (recordFields (payloadSchema .segment)) := rfl
    rw [hrec] at hd
    have hlook : lookupField "items" (recordFields (payloadSchema .segment)) =
        some (true, .array 1 1024 segmentItem) := rfl
    obtain ⟨hhi, _, hsum, hmin⟩ := counted hlook hd (by rfl)
    have hk := count_le_min hhi (show (arrayAt (.obj ms) "items").length *
      (minValid segmentItem + 1) ≤ n by omega)
    have hsum' : ((arrayAt (.obj ms) "items").map fun x => (canonical x).length + 1).sum ≤ n := by
      omega
    show lookups 6 + (if textAt (field (.obj ms) "stream") "name" = "authority" then
        closure 1 + payloadLocalCharge.scanAll (fun item => denotesCharge effectSchema item +
          lookups 2) (arrayAt (.obj ms) "items") + authorityOrdinalsCharge (.obj ms)
      else closure 1 + match SegmentKind (textAt (field (.obj ms) "stream") "name") with
        | some k => refSchemaCharge + closure 1 + lookups 1 +
          payloadLocalCharge.scanAll (fun item => denotesCharge (refSchema k) item)
            (arrayAt (.obj ms) "items")
        | none => {}) ≤ _
    unfold localBound
    simp only
    rw [add_assoc' (lookups 6) (closure 1)]
    refine add_le_add' (le_rfl' _) ?_
    split
    · rw [add_assoc' (closure 1)]
      refine add_le_add' (le_rfl' _) (le_trans' ?_ (le_max_left' _ _))
      have hs := scanAll_le ⟨(schemaRate effectSchema).per,
          (schemaRate effectSchema).base + lookups 2⟩
        (fun item => denotesCharge effectSchema item + lookups 2) (arrayAt (.obj ms) "items")
        (fun x _ => fits_plus (schema_fits effectSchema (by rfl) x) (lookups 2)) hsum' hk
      unfold authorityOrdinalsCharge
      simp only
      have hz := zipIdxCharge_mono hk
      have hl := times_le_times (c := lookups 2) hk
      simp only [Rate.at, le_def, add_objects, add_others, add_bytes, times_objects,
        times_others, times_bytes] at hs hz hl ⊢
      omega
    · refine add_le_add' (le_rfl' _) (le_trans' ?_ (le_max_right' _ _))
      split
      · next k _ =>
        have hs := scanAll_le (schemaRate (refSchema k))
          (fun item => denotesCharge (refSchema k) item) (arrayAt (.obj ms) "items")
          (fun x _ => schema_fits (refSchema k) (by cases k <;> rfl) x) hsum' hk
        rw [refRate_eq] at hs
        simp only [Rate.at, le_def, add_objects, add_others, add_bytes, times_objects,
          times_others, times_bytes] at hs ⊢
        omega
      · exact empty_le _
  | _ => exact absurd hd (fun h => h)

/-- Every kind's local rule fits its bound, the payload valid + inside `n` bytes. -/
theorem local_le (k : Kind) (p : Value) (n : Nat) (hd : Denotes (payloadSchema k) p)
    (hn : (canonical p).length ≤ n) : payloadLocalCharge k p ≤ localBound k n := by
  cases k
  case segment => exact segmentLocal_le p n hd hn
  case entryRevision =>
    cases p with
    | obj ms =>
      have hrec : payloadSchema .entryRevision =
          .record (recordFields (payloadSchema .entryRevision)) := rfl
      rw [hrec] at hd
      show targetsLocalCharge (.obj ms) + lookups 3 ≤ targetsBound n + lookups 3
      exact add_le_add' (targetsLocal_le (by rfl) hd hn) (le_rfl' _)
    | _ => exact absurd hd (fun h => h)
  case admissionReceipt =>
    cases p with
    | obj ms =>
      have hrec : payloadSchema .admissionReceipt =
          .record (recordFields (payloadSchema .admissionReceipt)) := rfl
      rw [hrec] at hd
      obtain ⟨bfs, hb, ht⟩ : ∃ bfs, lookupField "binding"
          (recordFields (payloadSchema .admissionReceipt)) = some (true, .record bfs) ∧
          lookupField "targets" bfs = some (true, targetsSchema) := ⟨_, rfl, rfl⟩
      have hd' := hd
      simp only [Denotes] at hd'
      obtain ⟨c, hc, hcd⟩ := fieldsDenote_lookup hb hd'.2.2
      cases c with
      | obj bms =>
        have hfield : field (.obj ms) "binding" = .obj bms := by simp [field, hc]
        have hlen := member_length_le hc
        show lookups 6 + targetsLocalCharge (field (.obj ms) "binding") + headLocalCharge ≤
          lookups 6 + targetsBound n + headLocalCharge
        rw [hfield]
        exact add_le_add' (add_le_add' (le_rfl' _) (targetsLocal_le ht hcd (by omega)))
          (le_rfl' _)
      | _ => exact absurd hcd (fun h => h)
    | _ => exact absurd hd (fun h => h)
  case historyNode =>
    cases p with
    | obj ms =>
      have hrec : payloadSchema .historyNode =
          .record (recordFields (payloadSchema .historyNode)) := rfl
      rw [hrec] at hd
      have hlook : lookupField "children" (recordFields (payloadSchema .historyNode)) =
          some (true, .array 1 1024 edgeSchema) := rfl
      obtain ⟨hhi, _, hsum, hmin⟩ := counted hlook hd (by rfl)
      have hk := count_le_min hhi (show (arrayAt (.obj ms) "children").length *
        (minValid edgeSchema + 1) ≤ n by omega)
      simp only [payloadLocalCharge, localBound, childrenLocalCharge, lookups, le_def,
        add_objects, add_others, add_bytes, times_objects, times_others, times_bytes,
        cell_objects, cell_others, cell_bytes, box1_objects, box1_others, box1_bytes,
        closure_objects, closure_others, closure_bytes]
      omega
    | _ => exact absurd hd (fun h => h)
  case evidence =>
    cases p with
    | obj ms =>
      have hrec : payloadSchema .evidence = .record (recordFields (payloadSchema .evidence)) :=
        rfl
      rw [hrec] at hd
      have hlook : lookupField "kernels" (recordFields (payloadSchema .evidence)) =
          some (true, .array 1 16 kernelResultSchema) := rfl
      obtain ⟨hhi, _, _, _⟩ := counted hlook hd (by rfl)
      simp only [payloadLocalCharge, localBound, nodupCharge, lookups, le_def, add_objects,
        add_others, add_bytes, times_objects, times_others, times_bytes, cell_objects,
        cell_others, cell_bytes, box1_objects, box1_others, box1_bytes, closure_objects,
        closure_others, closure_bytes]
      omega
    | _ => exact absurd hd (fun h => h)
  all_goals exact le_rfl' _

/-! ### One read -/

theorem decodeRate_base_le (n : Nat) : (⟨4, 4, 160⟩ : Charge) ≤ decodeRate.at n := by
  unfold Rate.at decodeRate
  exact le_add_left' _ _

/-- A record read past the digest: decode + the result object. -/
theorem recordRead_le (hdec : ∀ b : ByteArray, decodeCharge b ≤ decodeRate.at b.size)
    (kind : Kind) (bytes : List UInt8) :
    decodeRecordCharge payloadAdmissibleCharge kind bytes +
        (match decodeRecord kind bytes with
          | .ok _ => ctorS 1 1
          | .error (.unsupported _) => {}
          | .error _ => box1) ≤ recordReadBound kind bytes.length := by
  have hd := decodeRecord_le hdec kind bytes
    (fun p hp hn => local_le kind p bytes.length hp hn)
  have hres : (match decodeRecord kind bytes with
      | .ok _ => ctorS 1 1
      | .error (.unsupported _) => {}
      | .error _ => box1) ≤ ctorS 1 1 + box1 := by
    split
    · exact le_add_right' _ _
    · exact empty_le _
    · exact le_add_left' _ _
  unfold recordReadBound
  calc _ ≤ (toByteArrayCharge bytes.length + decodeRate.at bytes.length +
          printBound bytes.length +
          (schemaRate (envelopeSchema (payloadSchema kind))).at bytes.length + headerBound +
          localBound kind bytes.length) + (ctorS 1 1 + box1) := add_le_add' hd hres
    _ = _ := by ac_rfl

/-- A read's charge fits the reference's bound, whatever the source. -/
theorem readCharge_le (hdec : ∀ b : ByteArray, decodeCharge b ≤ decodeRate.at b.size)
    (ref : ObjectRef) (source : SourceRead) (held : Bool) :
    readObjectCharge payloadAdmissibleCharge ref source held ≤ readBound ref := by
  unfold readObjectCharge readBound
  rw [add_assoc']
  refine add_le_add' (le_rfl' _) ?_
  split
  · exact empty_le _
  · split
    · -- io
      cases ref with
      | blob _ => exact le_add_left' _ _
      | record r =>
        have hb := decodeRate_base_le r.bytes
        unfold recordReadBound
        simp only [le_def, add_objects, add_others, add_bytes, ctor_objects, ctor_others,
          ctor_bytes, box1_objects, box1_others, box1_bytes] at hb ⊢
        omega
    · next bytes =>
      split
      · exact empty_le _
      · next hlen =>
        have hn : bytes.length = ref.bytes := by
          by_cases h : bytes.length = ref.bytes
          · exact h
          · exact absurd h hlen
        rw [hn]
        refine add_le_add' (le_rfl' _) ?_
        split
        · exact empty_le _
        · cases ref with
          | blob _ =>
            show box1 + (if held then box1 else {}) ≤ ctor 3 + box1
            split <;> decide
          | record r =>
            have := recordRead_le hdec r.kind bytes
            simp only [ObjectRef.bytes] at hn
            rw [hn] at this
            exact this
    · exact empty_le _

end FvapiProof.Store.CostRead


