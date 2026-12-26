import FvapiProof.Store.CostRead

/-! E-A40 slice 2a (iv): `valueEdgesCharge` per printed byte. A reference object (an
`objectRefOf` hit + its cell: ≤ 5 objects / 96 B, with a kind ≤ 7 / 136 B) spans ≥ 23 (≥ 39)
bytes; a miss pays one `some` per present `sha256`/`bytes`/`kind` key, each ≥ 7 key bytes,
disjoint from the children it then visits; a generation's `previous` filter one cell per
≥ 5-byte member. -/

namespace FvapiProof.Store.CostEdges

open Fvapi.Json FvapiSpec.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.Cost FvapiProof.Store.CostJson FvapiProof.Store.CostGraph
open FvapiProof.Store.CostBound FvapiProof.Store.CostRead

/-- The edge coefficient (1/`scale` units per byte). -/
def edgeCoef : Charge := perBytes ⟨5, 0, 96⟩ 23

theorem kindOfName_size {s : String} {k : Kind} (h : kindOfName s = some k) :
    6 ≤ s.utf8ByteSize := by
  have hk := List.find?_some h
  simp only [beq_iff_eq] at hk
  subst hk
  cases k <;> decide

/-! ### Key bytes of distinct members -/

/-- Key part of a member: `"key":` + its separator. -/
def keyCost (m : String × Value) : Nat := (strText m.1).length + 1

/-- The key parts of the present members among `keys`. -/
def presentKeys (ms : List (String × Value)) : List String → List (String × Nat)
  | [] => []
  | k :: ks => (match member (.obj ms) k with
      | some _ => [(k, (strText k).length + 1)]
      | none => []) ++ presentKeys ms ks

theorem presentKeys_keys (ms : List (String × Value)) : ∀ ks : List String,
    ((presentKeys ms ks).map Prod.fst).Sublist ks
  | [] => List.Sublist.slnil
  | k :: ks => by
    have ih := presentKeys_keys ms ks
    simp only [presentKeys]
    cases member (.obj ms) k with
    | none => simpa using ih.cons k
    | some _ => simpa using ih.cons_cons k

theorem presentKeys_mem (ms : List (String × Value)) : ∀ (ks : List String)
    (item : String × Nat), item ∈ presentKeys ms ks →
    ∃ c, member (.obj ms) item.1 = some c ∧ item.2 = keyCost (item.1, c)
  | [], _, h => by simp [presentKeys] at h
  | k :: ks, item, h => by
    simp only [presentKeys, List.mem_append] at h
    rcases h with hhead | htail
    · cases hm : member (.obj ms) k with
      | none => simp [hm] at hhead
      | some c =>
        simp only [hm, List.mem_singleton] at hhead
        subst hhead
        exact ⟨c, hm, rfl⟩
    · exact presentKeys_mem ms ks item htail

/-- Distinct present keys' parts fit the members' key parts. -/
theorem presentKeys_le (ms : List (String × Value)) (ks : List String) (hnd : ks.Nodup) :
    ((presentKeys ms ks).map Prod.snd).sum ≤ (ms.map keyCost).sum := by
  have unique := (presentKeys_keys ms ks).nodup hnd
  have matched : ∀ item ∈ presentKeys ms ks, ∃ cap ∈ ms.map (fun m => (m.1, keyCost m)),
      item.1 = cap.1 ∧ item.2 ≤ cap.2 := by
    intro item hitem
    obtain ⟨c, hm, hc⟩ := presentKeys_mem ms ks item hitem
    exact ⟨(item.1, keyCost (item.1, c)), List.mem_map.mpr ⟨(item.1, c), member_mem hm, rfl⟩,
      rfl, Nat.le_of_eq hc⟩
  have budget := FvapiProof.Store.Formats.weighted_budget _ _ unique matched
  simpa only [List.map_map, Function.comp_def] using budget

/-- An object's bytes split into its key parts + its children + the braces. -/
theorem obj_split (ms : List (String × Value)) :
    (ms.map keyCost).sum + (ms.map fun m => (canonical m.2).length).sum + 1 ≤
      (canonical (.obj ms)).length := by
  have h := members_cost_le ms
  have hsum : ∀ xs : List (String × Value),
      (xs.map fun m => FvapiProof.Store.Formats.memberCost m + 1).sum =
        (xs.map keyCost).sum + (xs.map fun m => (canonical m.2).length).sum + xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, keyCost,
        FvapiProof.Store.Formats.memberCost] at ih ⊢
      omega
  rw [hsum] at h
  omega

theorem strText_sha256 : (strText "sha256").length = 8 := by decide
theorem strText_bytes : (strText "bytes").length = 7 := by decide
theorem strText_kind : (strText "kind").length = 6 := by decide

/-- The present `sha256`/`bytes`/`kind` key parts. -/
theorem keys3_sum (ms : List (String × Value)) :
    ((presentKeys ms ["sha256", "bytes", "kind"]).map Prod.snd).sum =
      (if (member (.obj ms) "sha256").isSome then 9 else 0) +
      (if (member (.obj ms) "bytes").isSome then 8 else 0) +
      (if (member (.obj ms) "kind").isSome then 7 else 0) := by
  simp only [presentKeys, strText_sha256, strText_bytes, strText_kind]
  cases member (.obj ms) "sha256" <;> cases member (.obj ms) "bytes" <;>
    cases member (.obj ms) "kind" <;> simp

/-- A miss: the node's `some`s over its present key parts, its children over theirs. -/
theorem miss_leaf (ms : List (String × Value)) (c₀ : Charge) (K : Nat)
    (hK : K ≤ ((presentKeys ms ["sha256", "bytes", "kind"]).map Prod.snd).sum)
    (hc : times scale c₀ ≤ times K edgeCoef)
    (hRM : times scale (referencesMembersCharge ms) ≤
      times (ms.map fun m => (canonical m.2).length).sum edgeCoef) :
    times scale (c₀ + referencesMembersCharge ms) ≤
      times (canonical (.obj ms)).length edgeCoef := by
  have hkeys := presentKeys_le ms ["sha256", "bytes", "kind"] (by decide)
  have hsplit := obj_split ms
  rw [times_add]
  calc times scale c₀ + times scale (referencesMembersCharge ms)
      ≤ times K edgeCoef + times (ms.map fun m => (canonical m.2).length).sum edgeCoef :=
        add_le_add' hc hRM
    _ = times (K + (ms.map fun m => (canonical m.2).length).sum) edgeCoef :=
        (add_times _ _ _).symm
    _ ≤ times (canonical (.obj ms)).length edgeCoef := times_le_times (by omega) _

/-- Two present members: a reference without a kind spans ≥ 23 bytes. -/
theorem blob_size {ms : List (String × Value)} {h : String} {n : Int}
    (hS : member (.obj ms) "sha256" = some (.str h))
    (hB : member (.obj ms) "bytes" = some (.int n)) : 23 ≤ (canonical (.obj ms)).length := by
  have hc := fieldCost_sum_le ms [("sha256", true, .object), ("bytes", true, .object)]
    (by decide)
  have h1 := str_length_ge h
  have h2 := int_length n
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fieldCost, hS, hB,
    strText_sha256, strText_bytes] at hc
  omega

/-- Three present members, a known kind name (≥ 6 bytes): ≥ 39 bytes. -/
theorem record_size {ms : List (String × Value)} {h k : String} {n : Int}
    (hS : member (.obj ms) "sha256" = some (.str h))
    (hB : member (.obj ms) "bytes" = some (.int n))
    (hK : member (.obj ms) "kind" = some (.str k)) (hk : 6 ≤ k.utf8ByteSize) :
    39 ≤ (canonical (.obj ms)).length := by
  have hc := fieldCost_sum_le ms
    [("sha256", true, .object), ("bytes", true, .object), ("kind", true, .object)] (by decide)
  have h1 := str_length_ge h
  have h2 := int_length n
  have h3 := str_length_ge k
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fieldCost, hS, hB, hK,
    strText_sha256, strText_bytes, strText_kind] at hc
  omega

/-! ### `objectRefOf` outcomes -/

theorem oro_sha {v : Value} (h : ∀ s, member v "sha256" ≠ some (.str s)) :
    objectRefOf v = none := by
  unfold objectRefOf
  split <;> simp_all

theorem oro_bytes {v : Value} (h : ∀ n, member v "bytes" ≠ some (.int n)) :
    objectRefOf v = none := by
  unfold objectRefOf
  split <;> simp_all

theorem oro_kind {v : Value} (hn : member v "kind" ≠ none)
    (h : ∀ k, member v "kind" ≠ some (.str k)) : objectRefOf v = none := by
  unfold objectRefOf
  split <;> simp_all

theorem oro_unknown {v : Value} {s k : String} {n : Int}
    (hS : member v "sha256" = some (.str s)) (hB : member v "bytes" = some (.int n))
    (hK : member v "kind" = some (.str k)) (hkn : kindOfName k = none) :
    objectRefOf v = none := by
  unfold objectRefOf
  split <;> simp_all

theorem oro_blob {v : Value} {s : String} {n : Int} (hS : member v "sha256" = some (.str s))
    (hB : member v "bytes" = some (.int n)) (hK : member v "kind" = none) :
    (objectRefOf v).isSome = true := by
  unfold objectRefOf
  split <;> simp_all

theorem oro_record {v : Value} {s k : String} {n : Int} {kd : Kind}
    (hS : member v "sha256" = some (.str s)) (hB : member v "bytes" = some (.int n))
    (hK : member v "kind" = some (.str k)) (hkn : kindOfName k = some kd) :
    (objectRefOf v).isSome = true := by
  unfold objectRefOf
  split <;> simp_all

theorem hit_cell (v : Value) (h : (objectRefOf v).isSome = true) (rest : Charge) :
    (match objectRefOf v with
      | some _ => cell
      | none => rest) = cell := by
  cases hv : objectRefOf v with
  | none => simp [hv] at h
  | some _ => rfl

theorem miss_rest (v : Value) (h : objectRefOf v = none) (rest : Charge) :
    (match objectRefOf v with
      | some _ => cell
      | none => rest) = rest := by
  rw [h]

theorem keys_sha (ms : List (String × Value)) {c : Value} (h : member (.obj ms) "sha256" = some c) :
    9 ≤ ((presentKeys ms ["sha256", "bytes", "kind"]).map Prod.snd).sum := by
  rw [keys3_sum]; simp only [h, Option.isSome_some, ↓reduceIte]; omega

theorem keys_sha_bytes (ms : List (String × Value)) {c d : Value}
    (h : member (.obj ms) "sha256" = some c) (h' : member (.obj ms) "bytes" = some d) :
    17 ≤ ((presentKeys ms ["sha256", "bytes", "kind"]).map Prod.snd).sum := by
  rw [keys3_sum]; simp only [h, h', Option.isSome_some, ↓reduceIte]; omega

theorem keys_all (ms : List (String × Value)) {c d e : Value}
    (h : member (.obj ms) "sha256" = some c) (h' : member (.obj ms) "bytes" = some d)
    (h'' : member (.obj ms) "kind" = some e) :
    24 ≤ ((presentKeys ms ["sha256", "bytes", "kind"]).map Prod.snd).sum := by
  rw [keys3_sum]; simp only [h, h', h'', Option.isSome_some, ↓reduceIte]; omega

mutual
theorem references_fits : ∀ v : Value,
    times scale (referencesCharge v) ≤ times (canonical v).length edgeCoef
  | .null => by
    simp only [referencesCharge, objectRefOfCharge, objectRefOf, member]; exact empty_le _
  | .bool _ => by
    simp only [referencesCharge, objectRefOfCharge, objectRefOf, member]; exact empty_le _
  | .int _ => by
    simp only [referencesCharge, objectRefOfCharge, objectRefOf, member]; exact empty_le _
  | .str _ => by
    simp only [referencesCharge, objectRefOfCharge, objectRefOf, member]; exact empty_le _
  | .arr xs => by
    have ih := referencesList_fits xs
    have hlen := arr_length xs
    have hle : (xs.map fun x => (canonical x).length).sum ≤
        (xs.map fun x => (canonical x).length + 1).sum := by
      clear ih hlen
      induction xs with
      | nil => simp
      | cons x xs ihx => simp only [List.map_cons, List.sum_cons]; omega
    simp only [referencesCharge, objectRefOfCharge, objectRefOf, member]
    rw [empty_add']
    exact le_trans' ih (times_le_times (by omega) _)
  | .obj ms => by
    have ih := referencesMembers_fits ms
    simp only [referencesCharge]
    cases hS : member (.obj ms) "sha256" with
    | none =>
      rw [oro_sha (v := .obj ms) (by simp [hS])]
      simp only [objectRefOfCharge, hS]
      exact miss_leaf ms {} 0 (Nat.zero_le _) (empty_le _) ih
    | some vS =>
      cases vS with
      | str h =>
        cases hB : member (.obj ms) "bytes" with
        | none =>
          rw [oro_bytes (v := .obj ms) (by simp [hB])]
          simp only [objectRefOfCharge, hS, hB]
          exact miss_leaf ms _ 9 (keys_sha ms hS) (by decide) ih
        | some vB =>
          cases vB with
          | int n =>
            cases hK : member (.obj ms) "kind" with
            | none =>
              obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (oro_blob (v := .obj ms) hS hB hK)
              rw [hr]
              simp only [objectRefOfCharge, hS, hB, hK]
              exact le_trans' (by decide) (times_le_times (blob_size hS hB) _)
            | some vK =>
              cases vK with
              | str k =>
                cases hkn : kindOfName k with
                | none =>
                  rw [oro_unknown (v := .obj ms) hS hB hK hkn]
                  simp only [objectRefOfCharge, hS, hB, hK, hkn, Option.isSome_none,
                    Bool.false_eq_true, ↓reduceIte]
                  exact miss_leaf ms _ 24 (keys_all ms hS hB hK) (by decide) ih
                | some kd =>
                  obtain ⟨r, hr⟩ :=
                    Option.isSome_iff_exists.mp (oro_record (v := .obj ms) hS hB hK hkn)
                  rw [hr]
                  simp only [objectRefOfCharge, hS, hB, hK, hkn, Option.isSome_some, ↓reduceIte]
                  exact le_trans' (by decide)
                    (times_le_times (record_size hS hB hK (kindOfName_size hkn)) _)
              | _ =>
                rw [oro_kind (v := .obj ms) (by simp [hK]) (by simp [hK])]
                simp only [objectRefOfCharge, hS, hB, hK]
                exact miss_leaf ms _ 24 (keys_all ms hS hB hK) (by decide) ih
          | _ =>
            rw [oro_bytes (v := .obj ms) (by simp [hB])]
            simp only [objectRefOfCharge, hS, hB]
            exact miss_leaf ms _ 17 (keys_sha_bytes ms hS hB) (by decide) ih
      | _ =>
        rw [oro_sha (v := .obj ms) (by simp [hS])]
        simp only [objectRefOfCharge, hS]
        exact miss_leaf ms _ 9 (keys_sha ms hS) (by decide) ih
theorem referencesList_fits : ∀ xs : List Value,
    times scale (referencesListCharge xs) ≤
      times (xs.map fun x => (canonical x).length).sum edgeCoef
  | [] => empty_le _
  | x :: xs => by
    simp only [referencesListCharge, List.map_cons, List.sum_cons]
    rw [times_add, add_times]
    exact add_le_add' (references_fits x) (referencesList_fits xs)
theorem referencesMembers_fits : ∀ ms : List (String × Value),
    times scale (referencesMembersCharge ms) ≤
      times (ms.map fun m => (canonical m.2).length).sum edgeCoef
  | [] => empty_le _
  | (k, v) :: ms => by
    simp only [referencesMembersCharge, List.map_cons, List.sum_cons]
    rw [times_add, add_times]
    exact add_le_add' (references_fits v) (referencesMembers_fits ms)
end

/-! ### A read value's edges -/

theorem canonical_pos (v : Value) : 1 ≤ (canonical v).length := by
  cases v with
  | int n => exact int_length n
  | str t => have := str_length_ge t; omega
  | null => simp [canonical]
  | bool b => cases b <;> simp [canonical]
  | arr xs => simp [canonical]
  | obj ms => simp [canonical]

theorem members_five (ms : List (String × Value)) :
    5 * ms.length ≤ (canonical (.obj ms)).length := by
  have h := members_cost_le ms
  have hge : 5 * ms.length ≤
      (ms.map fun m => FvapiProof.Store.Formats.memberCost m + 1).sum := by
    clear h
    induction ms with
    | nil => simp
    | cons m ms ih =>
      have hm : 5 ≤ FvapiProof.Store.Formats.memberCost m + 1 := by
        have := strText_length_ge m.1
        have := canonical_pos m.2
        show 5 ≤ (strText m.1).length + 1 + (canonical m.2).length + 1
        omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  omega

theorem filter_child_sum (ms : List (String × Value)) (q : String × Value → Bool) :
    ((ms.filter q).map fun m => (canonical m.2).length).sum ≤
      (ms.map fun m => (canonical m.2).length).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega

/-- A read value's edges per printed byte of its payload. -/
theorem valueEdges_le (kind : Kind) (p : Value) :
    valueEdgesCharge (.record kind p) ≤ (edgesRate kind).at (canonical p).length := by
  apply le_at
  unfold valueEdgesCharge edgesRate
  show times scale _ ≤ times _ _ + times scale {}
  have h0 : times scale ({} : Charge) = {} := rfl
  rw [h0, add_empty']
  by_cases hk : kind = .generation
  · subst hk
    simp only [↓reduceIte]
    cases p with
    | obj ms =>
      simp only
      have hf := referencesMembers_fits (ms.filter fun kv => kv.1 != "previous")
      have hsum := filter_child_sum ms (fun kv => kv.1 != "previous")
      have hsplit := obj_split ms
      have h5 := members_five ms
      have hlen : (ms.filter fun kv => kv.1 != "previous").length ≤ ms.length :=
        List.length_filter_le _ _
      have hcell := perBytes_spread cell (d := 5) (by decide)
      rw [times_add, times_add]
      calc times scale (times (ms.filter fun kv => kv.1 != "previous").length cell) +
            times scale (referencesMembersCharge (ms.filter fun kv => kv.1 != "previous"))
          ≤ times (canonical (.obj ms)).length (perBytes cell 5) +
              times (canonical (.obj ms)).length edgeCoef := by
            refine add_le_add' ?_ (le_trans' hf (times_le_times (by omega) _))
            rw [times_comm']
            calc times (ms.filter fun kv => kv.1 != "previous").length (times scale cell)
                ≤ times (ms.filter fun kv => kv.1 != "previous").length
                    (times 5 (perBytes cell 5)) := times_mono _ hcell
              _ = times ((ms.filter fun kv => kv.1 != "previous").length * 5)
                    (perBytes cell 5) := times_times _ _ _
              _ ≤ times (canonical (.obj ms)).length (perBytes cell 5) :=
                  times_le_times (by omega) _
        _ = _ := by unfold edgeCoef; ac_rfl
    | _ => exact empty_le _
  · simp only [hk, ↓reduceIte]
    rw [add_empty']
    exact references_fits p

theorem rateAt_mono (r : Rate) {n m : Nat} (h : n ≤ m) : r.at n ≤ r.at m := by
  unfold Rate.at
  refine add_le_add' ?_ (le_rfl' _)
  simp only [le_def, ceilDiv_objects, ceilDiv_others, ceilDiv_bytes, times_objects,
    times_others, times_bytes]
  exact ⟨Nat.div_le_div_right (by have := Nat.mul_le_mul_right r.per.objects h; omega),
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right r.per.others h; omega),
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right r.per.bytes h; omega)⟩

theorem decodePayload_ok {kind : Kind} {v p : Value} (h : decodePayload kind v = .ok p) :
    p = field v "payload" := by
  unfold decodePayload at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; exact h.symm)
    | simp at h

theorem decodeRecord_ok {kind : Kind} {bytes : ByteArray} {p : Value}
    (h : decodeRecord kind bytes = .ok p) : ∃ value,
      Fvapi.Json.decode bytes = .ok value ∧ GenericValue bytes value ∧
      p = field value "payload" := by
  unfold decodeRecord at h
  split at h
  · simp at h
  · next value hv =>
    split at h
    · next hg => exact ⟨value, hv, hg, decodePayload_ok h⟩
    · simp at h

/-- A record value's payload prints within its record. -/
theorem payload_size {kind : Kind} {bytes : ByteArray} {p : Value}
    (h : decodeRecord kind bytes = .ok p) : (canonical p).length ≤ bytes.size := by
  obtain ⟨value, _, hg, rfl⟩ := decodeRecord_ok h
  have hcan : (Fvapi.Json.print value).data.toList = canonical value :=
    FvapiProof.Json.print_exact value
  have hlen : (canonical value).length = bytes.size := by
    rw [hg.1, FvapiProof.Bytes.size_toList, hcan]
  obtain ⟨ms, c, rfl, hc⟩ := payload_present hg.2.1
  have hfield : field (.obj ms) "payload" = c := by simp [field, hc]
  rw [hfield]
  have := member_length_le hc
  omega

/-- One read: its charge + its value's edges fit the reference's read + edge bounds. -/
theorem read_edges_le (hdec : ∀ b : ByteArray, decodeCharge b ≤ decodeRate.at b.size)
    (hash : Hash) (ref : ObjectRef) (source : SourceRead) (held : Bool) :
    readObjectCharge payloadAdmissibleCharge ref source held +
        (match readObject hash ref source with
          | .ok v => valueEdgesCharge v
          | .error _ => {}) ≤ readBound ref + edgesBound ref := by
  refine add_le_add' (readCharge_le hdec ref source held) ?_
  split
  · next v hv =>
    cases source with
    | bytes bytes =>
      unfold readObject at hv
      by_cases hval : ref.Valid
      · by_cases hlen : bytes.size = ref.bytes
        · by_cases hdig : hash bytes = ref.digest
          · simp only [hval, not_true_eq_false, ↓reduceIte, hlen, ne_eq, hdig] at hv
            cases ref with
            | blob _ =>
              simp only [Except.ok.injEq] at hv
              subst hv
              exact empty_le _
            | record r =>
              cases hd : decodeRecord r.kind bytes with
              | error e => simp [hd, Except.map] at hv
              | ok p =>
                simp only [hd, Except.map, Except.ok.injEq] at hv
                subst hv
                unfold edgesBound
                have hsz := payload_size hd
                simp only [ObjectRef.bytes] at hlen
                exact le_trans' (valueEdges_le r.kind p) (rateAt_mono _ (by omega))
          · simp [hval, hlen, hdig] at hv
        · simp [hval, hlen] at hv
      · simp [hval] at hv
    | _ =>
      unfold readObject at hv
      split at hv <;> simp at hv
  · exact empty_le _

end FvapiProof.Store.CostEdges




