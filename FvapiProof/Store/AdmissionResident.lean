import FvapiProof.Store.AdmissionWalk

/-! E-A40 C3c / erratum E-A55: the enqueue resident set `DevBudget.admissionResident` discharges
`drain_charge_le`'s residency premise. Behind a waiting ticket it is empty, so every drain resident
set contains it; a head ticket's set is its root's selection, contained in the drain's whenever the
drain runs over that same selection (no installation between its enqueue and the drain that starts
with it: driver invariant, kept a premise). -/

open private Fvapi.Store.DevBudget.valueBytes from Fvapi.Store.DevBudget

namespace FvapiProof.Store.AdmissionResident

open Fvapi.Json Fvapi.Store FvapiProof.Store.AdmissionWalk

theorem admissionResident_sub (queued : Bool) (selected : List ObjectKey)
    (R' : Std.HashSet ObjectKey)
    (head : queued = false → ∀ k, (Std.HashSet.ofList selected).contains k = true →
      R'.contains k = true) :
    ∀ k, (DevBudget.admissionResident queued selected).contains k = true →
      R'.contains k = true := by
  intro k hk
  cases queued with
  | true => simp [DevBudget.admissionResident] at hk
  | false => exact head rfl k (by simpa [DevBudget.admissionResident] using hk)

/-- A drain prefix over selection `selected` whose tickets were admitted behind a waiting ticket
(`queued`) or as head over `selected`: the batch charge with resident set `ofList selected` is at
most the sum of the admitted charges (`drain_charge_le` with `hres` discharged). -/
theorem drain_charge_le_queue (selected : List ObjectKey) (D : ObjectObservations)
    (header : Value)
    (tickets : List (Bool × List ObjectKey × ObjectObservations × Value × Value × Nat))
    (hadm : ∀ t ∈ tickets, DevBudget.admissionBytes (DevBudget.admissionResident t.1 t.2.1)
      t.2.2.1 ⟨t.2.2.2.1, []⟩ t.2.2.2.2.1 = some t.2.2.2.2.2)
    (hagree : ∀ t ∈ tickets, Agree D t.2.2.1)
    (hhead : ∀ t ∈ tickets, t.1 = false → t.2.1 = selected)
    (hheader : Fvapi.Store.DevBudget.valueBytes header ≤
      (tickets.map fun t => Fvapi.Store.DevBudget.valueBytes t.2.2.2.1).sum) :
    DevBudget.chargedBytes (Std.HashSet.ofList selected) D ⟨header, []⟩
        (tickets.map fun t => t.2.2.2.2.1) ≤ (tickets.map fun t => t.2.2.2.2.2).sum := by
  have h := drain_charge_le (Std.HashSet.ofList selected) D header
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
      refine admissionResident_sub t.1 t.2.1 _ (fun hq k hk => ?_)
      rw [hhead t ht hq] at hk
      exact hk)
    (by simpa only [List.map_map, Function.comp_def] using hheader)
  simpa only [List.map_map, Function.comp_def] using h

#print axioms admissionResident_sub
#print axioms drain_charge_le_queue

end FvapiProof.Store.AdmissionResident
