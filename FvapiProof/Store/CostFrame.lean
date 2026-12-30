import FvapiProof.Store.CostRegion
import FvapiProof.Store.CostRoots
import FvapiProof.Store.CostCarry
import FvapiRef.Store.CostFrame

/-! E-A40 v2.1 C8a-1 (`FvapiRef/Store/CostFrame.lean`): frame bounds over C4's run model
(arithmetic, no native claim). (T1) `exit_le`: an early exit + its response ≤ the full path + the
largest response; (T2) `frame_le` + `frame_stop_le`: every point of a frame run — entry, run points,
exit — along a prefix of a full path + one response, a full path, or a stop inside a phase ≤
`frameBound`; (T3) closed forms with C1's r values: a max over phases exactly where a C1 row
releases, sums where retention stays; (T4) `loop_le`: the model drain's loop under the hypothesis
`Released` (each iteration enters within base + the previous iteration's exit retention: the
incoming carry is gone), `drainLoop_le`: misfit iterations on prefixes n, n − 1, … from a carry ≤
the n-ticket spine; (T5) `nested_child` + `loop_child`: a directly called callee or the loop = a
fitting child (C4 T8); (T6) monotonicity of every frame bound and of the loop bound in its
parameters (same shape; not admission monotonicity); (T7) `drain_carry`: the nested batch's
input carry over the synthesized header ≤ Σ its tickets' certified carries (μ; the header bound
stays a premise, HOLD). -/

namespace FvapiProof.Store.CostFrame

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.CostRegion FvapiProof.Store.CostRoots FvapiProof.Store.AdmissionWalk

/-! ### Folds + maxima -/

theorem fold_snoc (es : List RegionEvent) (e : RegionEvent) :
    regionFold (es ++ [e]) = (regionFold es).step e := by
  simp only [regionFold, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem peak_own (es : List RegionEvent) (b : Nat) :
    regionPeak (es ++ [.own b]) = max (regionFold es).peak ((regionFold es).held + b) := by
  unfold regionPeak
  rw [fold_snoc]
  simp only [RegionCharge.step]
  omega

theorem held_le_peak (es : List RegionEvent) : (regionFold es).held ≤ regionPeak es := by
  unfold regionPeak
  exact Nat.le_max_right _ _

theorem ctorCell_bytes : ctorCell = 16 := rfl

theorem le_listMax {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ listMax xs
  | [], h => by simp at h
  | y :: rest, h => by
    simp only [listMax]
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMax h) (Nat.le_max_right _ _)

/-- A run from `a + h` = the run from `h`, shifted by `a`. -/
theorem runPoints_add (a : Nat) : ∀ (h : Nat) (runs : List RegionRun),
    runPoints (a + h) runs = (runPoints h runs).map (a + ·)
  | _, [] => rfl
  | h, .own b :: rest => by
    show (a + h + b) :: runPoints (a + h + b) rest =
      ((h + b) :: runPoints (h + b) rest).map (a + ·)
    rw [List.map_cons, Nat.add_assoc, runPoints_add a (h + b) rest]
  | h, .child xs e :: rest => by
    show xs.map (a + h + ·) ++ runPoints (a + h + e) rest =
      (xs.map (h + ·) ++ runPoints (h + e) rest).map (a + ·)
    have hf : (fun x => a + h + x) = ((fun x => a + x) ∘ fun x => h + x) := by
      funext x
      simp only [Function.comp]
      omega
    rw [List.map_append, List.map_map, Nat.add_assoc a h e, runPoints_add a (h + e) rest, hf]

theorem runPoints_carry (carry : Nat) (runs : List RegionRun) :
    runPoints carry runs = (runPoints 0 runs).map (carry + ·) := by
  simpa using runPoints_add carry 0 runs

/-! ### (T1, T2) Exits -/

/-- T1: an early exit (a prefix of the full path) + its response ≤ the full path + the largest
response. -/
theorem exit_le (full es gs : List RegionEvent) (hsplit : full = es ++ gs) (b b' : Nat)
    (hb : b ≤ b') : regionPeak (es ++ [.own b]) ≤ regionPeak (full ++ [.own b']) := by
  subst hsplit
  rw [peak_own, peak_own]
  have h := fold_ge (regionFold es) gs
  have e : regionFold (es ++ gs) = gs.foldl RegionCharge.step (regionFold es) := by
    simp only [regionFold, List.foldl_append]
  rw [e]
  omega

theorem path_le_frameBound (response : Nat) (fulls : List (List RegionEvent))
    (full : List RegionEvent) (hfull : full ∈ fulls) :
    regionPeak (full ++ [.own response]) ≤
      listMax (fulls.map fun full => regionPeak (full ++ [.own response])) :=
  le_listMax (List.mem_map.mpr ⟨full, hfull, rfl⟩)

/-- A frame run's live points: its entry (the carry), each C4 run point, its exit. -/
def framePoints (carry : Nat) (runs : List RegionRun) : List Nat :=
  carry :: (runPoints carry runs ++ [carry + runHeld 0 runs])

/-- T2: a frame run exiting after a prefix of one of its full paths with one response interval
(refuse | invalid | cancelled): every point ≤ `frameBound`. -/
theorem frame_le (carry response : Nat) (fulls : List (List RegionEvent))
    (full es gs : List RegionEvent) (hfull : full ∈ fulls) (hsplit : full = es ++ gs)
    (b : Nat) (hb : b ≤ response) (runs : List RegionRun)
    (fits : FitsAll runs (es ++ [.own b])) :
    ∀ x ∈ framePoints carry runs, x ≤ frameBound carry fulls response := by
  intro x hx
  have h2 := exit_le full es gs hsplit b response hb
  have h3 := path_le_frameBound response fulls full hfull
  have hr := regionRun_le runs _ fits
  have hp := held_le_peak (es ++ [.own b])
  unfold frameBound
  rcases List.mem_cons.mp hx with hx | hx
  · subst hx
    omega
  · rcases List.mem_append.mp hx with hx | hx
    · rw [runPoints_carry] at hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have := hr.1 y hy
      omega
    · rw [List.mem_singleton] at hx
      subst hx
      have := hr.2
      omega

/-- T2: a frame run along a prefix of a full path (complete, or stopped inside its last phase:
a trap ends the process): every point ≤ `frameBound`. -/
theorem frame_stop_le (carry response : Nat) (fulls : List (List RegionEvent))
    (full es gs : List RegionEvent) (hfull : full ∈ fulls) (hsplit : full = es ++ gs)
    (runs : List RegionRun) (fits : FitsAll runs es) :
    ∀ x ∈ framePoints carry runs, x ≤ frameBound carry fulls response := by
  intro x hx
  have hr := regionRun_prefix_le runs es (gs ++ [.own response]) fits
  rw [← List.append_assoc, ← hsplit] at hr
  have h3 := path_le_frameBound response fulls full hfull
  unfold frameBound
  rcases List.mem_cons.mp hx with hx | hx
  · subst hx
    omega
  · rcases List.mem_append.mp hx with hx | hx
    · rw [runPoints_carry] at hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have := hr.1 y hy
      omega
    · rw [List.mem_singleton] at hx
      subst hx
      have := hr.2
      omega

/-! ### (T3) Closed forms with C1's r values -/

theorem modelBatch_peak (x : ModelBatchPhases) (b : Nat) :
    regionPeak (modelBatchPath x ++ [.own b]) =
      max (x.prelude + x.schema.peak)
        (max (x.prelude + 16 + x.analysis.peak)
          (max (x.prelude + 16 + x.program.peak)
            (max (x.prelude + 16 + x.program.retained + x.forecast.peak)
              (max (x.prelude + 16 + x.program.retained + x.run.peak)
                (x.prelude + 16 + x.program.retained + x.run.retained + b))))) := by
  simp only [modelBatchPath, Phase.schema, Phase.released, Phase.event, schema_bytes,
    released_bytes, List.cons_append, List.nil_append, regionPeak, regionFold, List.foldl_cons,
    List.foldl_nil, RegionCharge.step]
  apply Nat.le_antisymm
  · repeat' refine Nat.max_le.mpr ⟨?_, ?_⟩
    all_goals omega
  · repeat' refine Nat.max_le.mpr ⟨?_, ?_⟩
    all_goals omega

theorem batch_peak (x : BatchPhases) (b : Nat) :
    regionPeak (batchPath x ++ [.own b]) =
      max (x.prelude + x.schema.peak)
        (max (x.prelude + 16 + x.analysis.peak)
          (max (x.prelude + 16 + x.analysis.cumulative + x.writer.peak)
            (max (x.prelude + 16 + x.analysis.cumulative + x.writer.retained + x.guard.peak)
              (max (x.prelude + 16 + x.analysis.cumulative + x.writer.retained + x.finish.peak)
                (x.prelude + 16 + x.analysis.cumulative + x.writer.retained + x.finish.retained +
                  b))))) := by
  simp only [batchPath, Phase.schema, Phase.released, Phase.kept, Phase.event, schema_bytes,
    released_bytes, List.cons_append, List.nil_append, regionPeak, regionFold, List.foldl_cons,
    List.foldl_nil, RegionCharge.step]
  apply Nat.le_antisymm
  · repeat' refine Nat.max_le.mpr ⟨?_, ?_⟩
    all_goals omega
  · repeat' refine Nat.max_le.mpr ⟨?_, ?_⟩
    all_goals omega

theorem enqueue_peak (x : EnqueuePhases) (b : Nat) :
    regionPeak (enqueuePath x ++ [.own b]) =
      max (x.prelude + x.schema.peak)
        (max (x.prelude + 16 + x.parse.peak)
          (max (x.prelude + 16 + x.analysis.peak)
            (x.prelude + 16 + rootRetained .enqueueAnalysis x.retained x.analysis.cumulative +
              x.reply + x.ticket + b))) := by
  simp only [enqueuePath, Phase.schema, Phase.released, schema_bytes, released_bytes,
    List.cons_append, List.nil_append, regionPeak, regionFold, List.foldl_cons, List.foldl_nil,
    RegionCharge.step]
  omega

/-- Enqueued under a scalar `retained` (below 2^63, e.g. `limits.Valid` + `enqueueTicket` ok:
C1 `enqueue_retained_free`), E-A releases everything. -/
theorem enqueue_peak_scalar (x : EnqueuePhases) (b : Nat) (h : x.retained < 2 ^ 63) :
    regionPeak (enqueuePath x ++ [.own b]) =
      max (x.prelude + x.schema.peak)
        (max (x.prelude + 16 + x.parse.peak)
          (max (x.prelude + 16 + x.analysis.peak) (x.prelude + 16 + x.reply + x.ticket + b))) := by
  have r : rootRetained .enqueueAnalysis x.retained x.analysis.cumulative = 0 := by
    simp [rootRetained, h]
  rw [enqueue_peak, r]

/-- A cancelled enqueue: E-P keeps its 16 B token through the response. -/
theorem cancelled_peak (x : EnqueuePhases) (b : Nat) :
    regionPeak (cancelledPath x ++ [.own b]) =
      max (x.prelude + x.schema.peak)
        (max (x.prelude + 16 + x.parse.peak) (x.prelude + 32 + b)) := by
  simp only [cancelledPath, Phase.schema, ctorCell_bytes, schema_bytes, List.cons_append,
    List.nil_append, regionPeak, regionFold, List.foldl_cons, List.foldl_nil, RegionCharge.step]
  omega

theorem drain_peak (x : DrainPhases) (b : Nat) :
    regionPeak (drainPath x ++ [.own b]) =
      max (x.prelude + x.schema.peak)
        (max (x.prelude + 16 + x.prefixBytes + x.nested.peak)
          (x.prelude + 16 + x.prefixBytes + x.nested.retained + x.settle + b)) := by
  simp only [drainPath, Phase.schema, Phase.event, schema_bytes, List.cons_append,
    List.nil_append, regionPeak, regionFold, List.foldl_cons, List.foldl_nil, RegionCharge.step]
  omega

theorem poisoned_peak (x : DrainPhases) (b : Nat) :
    regionPeak (poisonedPath x ++ [.own b]) =
      max (x.prelude + x.schema.peak)
        (x.prelude + 16 + x.prefixBytes + x.poisoned + x.settle + b) := by
  simp only [poisonedPath, Phase.schema, schema_bytes, List.cons_append, List.nil_append,
    regionPeak, regionFold, List.foldl_cons, List.foldl_nil, RegionCharge.step]
  omega

/-! ### (T4) The model drain's loop -/

/-- Live points of a loop run: per iteration its entry, its C4 run points and its exit (before
the incoming carry is released). -/
def loopRunPoints : List (Nat × List RegionRun) → List Nat
  | [] => []
  | (entry, runs) :: rest =>
    entry :: (runPoints entry runs ++ [entry + runHeld 0 runs] ++ loopRunPoints rest)

/-- `Released`: iteration 0 enters within base + carry₀; iteration k + 1 enters within base +
iteration k's exit retention — the incoming carry is gone (C1 D-I: at the misfit self-call the
D-I-born roots are the new spine + fuel alone; the incoming spine is consumed `Array.mk → pop →
toList`; no parent root holds it; native = C8b). A hypothesis, never an axiom. -/
def Released (base : Nat) : Nat → List (Nat × List RegionRun) → Prop
  | _, [] => True
  | carry, (entry, runs) :: rest => entry ≤ base + carry ∧ Released base (runHeld 0 runs) rest

/-- Each iteration's peak from its carry; the next carry = the iteration path's exit `held`. -/
def loopBound (base : Nat) : Nat → List (List RegionEvent) → Nat
  | _, [] => 0
  | carry, path :: rest =>
    max (base + carry + regionPeak path) (loopBound base (regionFold path).held rest)

def LoopFits : List (List RegionRun) → List (List RegionEvent) → Prop
  | [], [] => True
  | runs :: rs, path :: ps => FitsAll runs path ∧ LoopFits rs ps
  | _, _ => False

/-- T4: every live point of a loop whose iterations fit their paths and enter as `Released`
says ≤ `loopBound`. -/
theorem loop_le (base : Nat) : ∀ (its : List (Nat × List RegionRun))
    (paths : List (List RegionEvent)) (carry carry' : Nat), carry ≤ carry' →
    Released base carry its → LoopFits (its.map Prod.snd) paths →
    ∀ x ∈ loopRunPoints its, x ≤ loopBound base carry' paths
  | [], _, _, _, _, _, _, x, hx => by simp [loopRunPoints] at hx
  | _ :: _, [], _, _, _, _, hfit, _, _ => by simp [LoopFits] at hfit
  | (entry, runs) :: rest, path :: ps, carry, carry', hc, hrel, hfit, x, hx => by
    simp only [Released] at hrel
    simp only [List.map_cons, LoopFits] at hfit
    have hr := regionRun_le runs path hfit.1
    have hp := held_le_peak path
    simp only [loopRunPoints] at hx
    simp only [loopBound]
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx
      omega
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rw [runPoints_carry] at hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          have := hr.1 y hy
          omega
        · rw [List.mem_singleton] at hx
          subst hx
          have := hr.2
          omega
      · have := loop_le base rest ps (runHeld 0 runs) (regionFold path).held hr.2 hrel.2 hfit.2
          x hx
        omega

/-- T4: every carry handed on (each non-final iteration's held) ≤ `s`, the first carry ≤ `s` ⇒
the loop ≤ base + s + the largest iteration peak. -/
theorem loopBound_le (base s : Nat) (final : List RegionEvent) :
    ∀ (ms : List (List RegionEvent)) (carry : Nat), carry ≤ s →
      (∀ p ∈ ms, (regionFold p).held ≤ s) →
      loopBound base carry (ms ++ [final]) ≤ base + s + listMax ((ms ++ [final]).map regionPeak)
  | [], carry, hc, _ => by
    simp only [List.nil_append, loopBound, List.map_cons, List.map_nil, listMax]
    omega
  | p :: ms, carry, hc, hh => by
    have hp : (regionFold p).held ≤ s := hh p (List.mem_cons_self ..)
    have ih := loopBound_le base s final ms (regionFold p).held hp
      (fun q hq => hh q (List.mem_cons_of_mem _ hq))
    simp only [List.cons_append, loopBound, List.map_cons, listMax]
    omega

/-- A misfit iteration hands on the new spine (C1 D-I). -/
theorem misfit_held (n c p : Nat) :
    (regionFold [misfitIteration n c p]).held = rootRetained .misfit n 0 := by
  simp only [misfitIteration, regionFold, List.foldl_cons, List.foldl_nil, RegionCharge.step]
  omega

theorem misfit_held_le (n m c p : Nat) (h : n ≤ m) :
    (regionFold [misfitIteration n c p]).held ≤ (times m cell).bytes := by
  rw [misfit_held]
  have hs := misfit_le_spine n 0
  rw [times_bytes] at hs ⊢
  exact Nat.le_trans hs (Nat.mul_le_mul_right _ h)

/-- The misfit iterations of a model drain: prefixes of length n, n − 1, … (each misfit drops
the last ticket). -/
def misfitPaths : Nat → List (Nat × Nat) → List (List RegionEvent)
  | _, [] => []
  | n, (c, p) :: rest => [misfitIteration n c p] :: misfitPaths (n - 1) rest

theorem misfitPaths_held : ∀ (n m : Nat) (ms : List (Nat × Nat)), n ≤ m →
    ∀ p ∈ misfitPaths n ms, (regionFold p).held ≤ (times m cell).bytes
  | _, _, [], _, p, hp => by simp [misfitPaths] at hp
  | n, m, (c, q) :: rest, hn, p, hp => by
    simp only [misfitPaths, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      exact misfit_held_le n m c q hn
    · exact misfitPaths_held (n - 1) m rest (by omega) p hp

/-- T4 for the model drain: misfits on prefixes n, n − 1, … then a final (fit | noNormalHeader)
path, from a first carry ≤ the n-ticket spine. -/
theorem drainLoop_le (base n : Nat) (ms : List (Nat × Nat)) (final : List RegionEvent)
    (carry : Nat) (hc : carry ≤ (times n cell).bytes) :
    loopBound base carry (misfitPaths n ms ++ [final]) ≤
      base + (times n cell).bytes + listMax ((misfitPaths n ms ++ [final]).map regionPeak) :=
  loopBound_le base _ final _ carry hc (misfitPaths_held n n ms (Nat.le_refl n))

/-! ### (T5) Nested children -/

/-- T5: a directly called callee's run (complete or stopped; no dispatch prelude) = a child
fitting (c, r, the callee's frame peak) (C4 T8): drain → batch, close → closeQueue (its
`closeQueueEvents`), continue → closeStore. -/
theorem nested_child (full : List RegionEvent) (response : Nat) (runs : List RegionRun)
    (es fs : List RegionEvent) (hsplit : es ++ fs = full ++ [.own response])
    (fits : FitsAll runs es) (c r e : Nat) (he : e ≤ r) :
    Fits (.child (runPoints 0 runs ++ [runHeld 0 runs]) e)
      (.child c r (regionPeak (full ++ [.own response]))) := by
  rw [← hsplit]
  exact regionRun_child runs es fs fits c r e he

/-- T5: the model drain's loop = a child of the drain frame (base 0: the frame holds the
request + loans; carry₀ = the selected spine). -/
theorem loop_child (its : List (Nat × List RegionRun)) (paths : List (List RegionEvent))
    (carry c r e : Nat) (hrel : Released 0 carry its) (hfit : LoopFits (its.map Prod.snd) paths)
    (he : e ≤ r) :
    Fits (.child (loopRunPoints its) e) (.child c r (loopBound 0 carry paths)) := by
  simp only [Fits]
  exact ⟨loop_le 0 its paths carry carry (Nat.le_refl _) hrel hfit, he⟩

/-- T5: the model-drain path's child = `drainPrefix`'s construction of the selected spine, then
the loop (consultant-53 G3): the spine is charged inside this child alone (its carry₀); the
construction points stay within it (`hcons`: `fittingPrefix` allocates one cell per selected
ticket, code reading; native = C8b). -/
theorem prefix_loop_child (cons : List Nat) (its : List (Nat × List RegionRun))
    (paths : List (List RegionEvent)) (carry c r e : Nat) (hcons : ∀ x ∈ cons, x ≤ carry)
    (hrel : Released 0 carry its) (hfit : LoopFits (its.map Prod.snd) paths) (he : e ≤ r) :
    Fits (.child (cons ++ loopRunPoints its) e)
      (.child c r (max carry (loopBound 0 carry paths))) := by
  simp only [Fits]
  refine ⟨fun x hx => ?_, he⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact Nat.le_trans (hcons x hx) (Nat.le_max_left _ _)
  · exact Nat.le_trans (loop_le 0 its paths carry carry (Nat.le_refl _) hrel hfit x hx)
      (Nat.le_max_right _ _)

/-! ### (T6) Monotonicity -/

def PathsLE : List (List RegionEvent) → List (List RegionEvent) → Prop
  | [], [] => True
  | p :: ps, q :: qs => EventsLE p q ∧ PathsLE ps qs
  | _, _ => False

theorem eventsLE_snoc : ∀ {es es' : List RegionEvent}, EventsLE es es' →
    ∀ {e e' : RegionEvent}, EventLE e e' → EventsLE (es ++ [e]) (es' ++ [e'])
  | [], [], _, _, _, he => by simp only [List.nil_append, EventsLE]; exact ⟨he, trivial⟩
  | _ :: _, _ :: _, h, _, _, he => by
    simp only [List.cons_append, EventsLE] at h ⊢
    exact ⟨h.1, eventsLE_snoc h.2 he⟩
  | [], _ :: _, h, _, _, _ => by simp [EventsLE] at h
  | _ :: _, [], h, _, _, _ => by simp [EventsLE] at h

theorem pathsMax_mono {r r' : Nat} (hr : r ≤ r') : ∀ {fulls fulls' : List (List RegionEvent)},
    PathsLE fulls fulls' →
    listMax (fulls.map fun full => regionPeak (full ++ [.own r])) ≤
      listMax (fulls'.map fun full => regionPeak (full ++ [.own r']))
  | [], [], _ => Nat.le_refl 0
  | _ :: _, _ :: _, h => by
    simp only [PathsLE] at h
    simp only [List.map_cons, listMax]
    have h1 := (regionFold_mono (eventsLE_snoc h.1 (show EventLE (.own r) (.own r') from hr))).2.2
    have h2 := pathsMax_mono hr h.2
    omega
  | [], _ :: _, h => by simp [PathsLE] at h
  | _ :: _, [], h => by simp [PathsLE] at h

/-- T6: the frame bound is monotone in its carry, its paths' events and its response. -/
theorem frameBound_mono {carry carry' response response' : Nat} (hc : carry ≤ carry')
    (hr : response ≤ response') {fulls fulls' : List (List RegionEvent)}
    (hf : PathsLE fulls fulls') :
    frameBound carry fulls response ≤ frameBound carry' fulls' response' := by
  have := pathsMax_mono hr hf
  unfold frameBound
  omega

/-- T6: the loop bound is monotone in its carry and its iterations' events. -/
theorem loopBound_mono (base : Nat) : ∀ {ps ps' : List (List RegionEvent)} {carry carry' : Nat},
    carry ≤ carry' → PathsLE ps ps' → loopBound base carry ps ≤ loopBound base carry' ps'
  | [], [], _, _, _, _ => Nat.le_refl 0
  | p :: ps, q :: qs, carry, carry', hc, h => by
    simp only [PathsLE] at h
    have hm := regionFold_mono h.1
    have ih := loopBound_mono base (carry := (regionFold p).held)
      (carry' := (regionFold q).held) hm.2.1 h.2
    simp only [loopBound]
    omega
  | [], _ :: _, _, _, _, h => by simp [PathsLE] at h
  | _ :: _, [], _, _, _, h => by simp [PathsLE] at h

theorem enqueueAnalysis_mono {n n' c c' : Nat} (hn : n ≤ n') (hc : c ≤ c') :
    rootRetained .enqueueAnalysis n c ≤ rootRetained .enqueueAnalysis n' c' := by
  simp only [rootRetained]
  split <;> split <;> omega

theorem modelBatch_mono {carry carry' : Nat} {x y : ModelBatchPhases} (hc : carry ≤ carry')
    (hpre : x.prelude ≤ y.prelude) (hs : x.schema.LE y.schema) (ha : x.analysis.LE y.analysis)
    (hp : x.program.LE y.program) (hf : x.forecast.LE y.forecast) (hw : x.run.LE y.run)
    (hb : x.response ≤ y.response) :
    frameBound carry [modelBatchPath x] x.response ≤
      frameBound carry' [modelBatchPath y] y.response := by
  apply frameBound_mono hc hb
  simp only [Phase.LE] at hs ha hp hf hw
  simp only [PathsLE, modelBatchPath, EventsLE, EventLE, Phase.schema, Phase.released,
    Phase.event, and_true]
  omega

theorem batch_mono {carry carry' : Nat} {x y : BatchPhases} (hc : carry ≤ carry')
    (hpre : x.prelude ≤ y.prelude) (hs : x.schema.LE y.schema) (ha : x.analysis.LE y.analysis)
    (hw : x.writer.LE y.writer) (hg : x.guard.LE y.guard) (hf : x.finish.LE y.finish)
    (hb : x.response ≤ y.response) :
    frameBound carry [batchPath x] x.response ≤ frameBound carry' [batchPath y] y.response := by
  apply frameBound_mono hc hb
  simp only [Phase.LE] at hs ha hw hg hf
  simp only [PathsLE, batchPath, EventsLE, EventLE, Phase.schema, Phase.released, Phase.kept,
    Phase.event, and_true]
  omega

theorem enqueue_mono {carry carry' : Nat} {x y : EnqueuePhases} (hc : carry ≤ carry')
    (hpre : x.prelude ≤ y.prelude) (hs : x.schema.LE y.schema) (hp : x.parse.LE y.parse)
    (ha : x.analysis.LE y.analysis) (hn : x.retained ≤ y.retained) (hy : x.reply ≤ y.reply)
    (ht : x.ticket ≤ y.ticket) (hb : x.response ≤ y.response) :
    frameBound carry (enqueuePaths x) x.response ≤
      frameBound carry' (enqueuePaths y) y.response := by
  apply frameBound_mono hc hb
  simp only [Phase.LE] at hs hp ha
  have he := enqueueAnalysis_mono hn ha.1
  simp only [PathsLE, enqueuePaths, enqueuePath, cancelledPath, EventsLE, EventLE, Phase.schema,
    Phase.released, and_true]
  omega

theorem drain_mono {carry carry' : Nat} {x y : DrainPhases} (hc : carry ≤ carry')
    (hpre : x.prelude ≤ y.prelude) (hs : x.schema.LE y.schema) (hd : x.prefixBytes ≤ y.prefixBytes)
    (hn : x.nested.LE y.nested) (hq : x.poisoned ≤ y.poisoned) (ht : x.settle ≤ y.settle)
    (hl : x.loop.LE y.loop) (hb : x.response ≤ y.response) :
    frameBound carry (drainPaths x) x.response ≤ frameBound carry' (drainPaths y) y.response := by
  apply frameBound_mono hc hb
  simp only [Phase.LE] at hs hn hl
  simp only [PathsLE, drainPaths, drainPath, poisonedPath, modelDrainPath, EventsLE, EventLE,
    Phase.schema, Phase.event, and_true]
  omega

/-! ### (T7) The nested batch's input carry -/

/-- The pure drain's synthesized batch header (DevRuntime `drain`: `op` batch, the selected
tickets' commands, no blobs). -/
def drainHeader (commands : List Value) : Value :=
  .object [("op", .str "batch"), ("commands", .arr commands), ("blobs", .arr [])]

/-- T7: μ's queue form (`drain_carry_le_queue`) at the drain's own synthesized header. -/
theorem drain_carry (selected : List ObjectKey) (D : ObjectObservations)
    (tickets : List (Bool × List ObjectKey × ObjectObservations × Value × Value × Nat))
    (hadm : ∀ t ∈ tickets, DevBudget.admissionBytes sha256 (DevBudget.admissionResident t.1 t.2.1)
      t.2.2.1 ⟨t.2.2.2.1, []⟩ t.2.2.2.2.1 = some t.2.2.2.2.2)
    (hagree : ∀ t ∈ tickets, Agree D t.2.2.1)
    (hhead : ∀ t ∈ tickets, t.1 = false → t.2.1 = selected)
    (hheader : (frameWrappers + valueHeld (drainHeader (tickets.map fun t => t.2.2.2.2.1))).bytes ≤
      (tickets.map fun t => (frameWrappers + valueHeld t.2.2.2.1).bytes).sum) :
    (batchCarry (Std.HashSet.ofList selected) D (drainHeader (tickets.map fun t => t.2.2.2.2.1))
        (tickets.map fun t => t.2.2.2.2.1)).bytes ≤
      (tickets.map fun t => ((ticketCarry (DevBudget.admissionResident t.1 t.2.1) t.2.2.1
        t.2.2.2.1 t.2.2.2.2.1).getD {}).bytes).sum :=
  FvapiProof.Store.CostCarry.drain_carry_le_queue selected D _ tickets hadm hagree hhead hheader

/-! ### Closed checks -/

/-- A release lowers the bound below the cumulative sum (218 B). -/
theorem modelBatch_released :
    regionPeak (modelBatchPath ⟨1, ⟨1, 16, 1⟩, ⟨100, 0, 100⟩, ⟨5, 5, 5⟩, ⟨100, 0, 100⟩,
      ⟨10, 10, 10⟩, 1⟩ ++ [.own 1]) = 122 := by decide

/-- Two misfits from a 2-ticket spine (48 B): rebased 148 B, C4's flat fold 172 B. -/
theorem loop_rebased :
    loopBound 0 48 [[misfitIteration 2 100 100], [misfitIteration 1 100 100]] = 148 := by decide

theorem loop_flat :
    48 + regionPeak [misfitIteration 2 100 100, misfitIteration 1 100 100] = 172 := by decide

/-- The cancelled enqueue keeps the parser's 16 B token over the continue path's prefix. -/
theorem cancelled_token :
    regionPeak (cancelledPath ⟨1, ⟨1, 16, 1⟩, ⟨5, 0, 5⟩, ⟨0, 0, 0⟩, 0, 0, 0, 0⟩ ++ [.own 20]) =
      regionPeak ((enqueuePath ⟨1, ⟨1, 16, 1⟩, ⟨5, 0, 5⟩, ⟨0, 0, 0⟩, 0, 0, 0, 0⟩).take 3 ++
        [.own 20]) + 16 := by decide

end FvapiProof.Store.CostFrame
