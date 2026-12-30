import FvapiProof.Store.CrashTemp

open private Fvapi.Store.ModelIO.action from Fvapi.Store.ModelIO

/-! U4B, B5: what a run draws for a command's ids + for its instance (contract
`docs/contracts/U4B-native.md` § 4): no call but the draw's own, nothing on the disk. -/
namespace FvapiProof.Store.CrashDemand

open Fvapi.Store Fvapi.Store.ModelIO
open FvapiSpec.StoreNative (Kernel)
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashDraw FvapiProof.Store.CrashTemp

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Draws ask]
  {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {k : Kernel} {purpose : EntropyPurpose}

/-- An evaluation's demand: an id, or word that there is none, a sick machine's alone; the policy
goes on with either. -/
theorem demand_keeps {m : MachineOf Held} (at' : At I m k t) (free : Free m)
    (untaped : sick ∨ m.persistence.taped = false) (head : m.program = .getRandom purpose :: rest)
    (next : ∀ (m' : MachineOf Held) (fact : Entropy), core m' = core m → Free m' →
      m'.activeJob = m.activeJob ∧ m'.allocating = m.allocating → m'.program = rest →
      At I m' k t → m'.lastFact = some fact → (∀ id, fact = .candidate id → Hex 32 id) →
      (sick ∨ ∃ id, fact = .candidate id) → Keeps hash sick ask (Good I) done m' k) :
    Keeps hash sick ask (Good I) done m k := by
  refine step_keeps head (fun _ _ _ _ h => by cases h) ⟨t, at'⟩ rfl ?_
  refine draw_keeps (t := t) (purpose := purpose) (rest := .randomDone :: rest)
    ⟨at'.whole, at'.holds, at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩
    untaped (.inl free.drawing) rfl free.first ?_
  intro m2 fact same2 program2 at2 idle told known sure
  refine step_keeps program2 (fun _ _ _ _ h => by cases h) ⟨t, at2⟩
    (m' := { m2 with program := rest, collectingEntropy := false }) ?_ ?_
  · unfold Fvapi.Store.ModelIO.action
    simp only [told, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rfl
  have whole : ({ m with collectingEntropy := false } : MachineOf Held) = m := by
    rw [← free.single]
  have same3 : core { m2 with program := rest, collectingEntropy := false } = core m :=
    (still_of same2 (fun x => core { x with collectingEntropy := false }) fun _ => rfl).trans
      (show core { m with collectingEntropy := false } = core m from congrArg core whole)
  exact next _ fact same3 (free.core same3 idle)
    ⟨still_of same2 MachineOf.activeJob fun _ => rfl,
      still_of same2 MachineOf.allocating fun _ => rfl⟩ rfl
    ⟨at2.whole, at2.holds, at2.table.keeps rfl rfl rfl rfl at2.table.buffers rfl rfl⟩ told
    (fun id is => (known id is).1)
    ((Classical.em sick).imp_right fun well => sure fun ill => absurd ill well)

/-- A run's instance: an id, or a sick machine's run ends. -/
theorem instance_keeps {m : MachineOf Held} (at' : At I m k t) (free : Free m)
    (untaped : sick ∨ m.persistence.taped = false) (head : m.program = .getInstance :: rest)
    (next : ∀ (m' : MachineOf Held) (id : String), Hex 32 id →
      core m' = core { m with instanceId := some id } → Free m' →
      m'.activeJob = m.activeJob ∧ m'.allocating = m.allocating → m'.program = rest →
      At I m' k t → Keeps hash sick ask (Good I) done m' k) :
    Keeps hash sick ask (Good I) done m k := by
  refine step_keeps head (fun _ _ _ _ h => by cases h) ⟨t, at'⟩ rfl ?_
  refine demand_keeps (rest := .instanceReady :: rest) (purpose := .instances)
    ⟨at'.whole, at'.holds, at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩
    (free.plain rfl) untaped rfl ?_
  intro m2 fact same2 free2 active2 program2 at2 told known sure
  cases fact with
  | candidate id =>
    refine step_keeps program2 (fun _ _ _ _ h => by cases h) ⟨t, at2⟩
      (m' := { m2 with program := rest, instanceId := some id }) ?_ ?_
    · unfold Fvapi.Store.ModelIO.action
      simp only [told]
      rfl
    have same3 : core { m2 with program := rest, instanceId := some id } =
        core { m with instanceId := some id } :=
      core_of same2 (fun x => core { x with instanceId := some id }) fun _ => rfl
    exact next _ id (known id rfl) same3
      ⟨free2.first, free2.drawing, free2.single⟩ active2 rfl
      ⟨at2.whole, at2.holds, at2.table.keeps rfl rfl rfl rfl at2.table.buffers rfl rfl⟩
  | _ =>
    refine inner_keeps program2 (fun _ _ _ _ h => by cases h) ⟨t, at2⟩
      (fun _ _ _ => sure.resolve_right fun ⟨_, is⟩ => by cases is) fun m3 ran => ?_
    unfold Fvapi.Store.ModelIO.action at ran
    simp only [told] at ran
    cases ran

end FvapiProof.Store.CrashDemand
