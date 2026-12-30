import FvapiRef.Store.CostFrame
open Fvapi.Store.Cost

/-! E-A40 C8a-2 CostFrame tie (law `.claude/rules/cost-frame.md`): evaluates every CostFrame path
function on sentinel phases, one per structure field (field i = phase (1000 + 10i, 2000 + 10i,
3000 + 10i) | own 4000 + i), and prints each path's r-kind tokens with the field that supplies
them (`KINDS <frame>/<path> t…`); `c8-frames.py` compares the lines with `C1Roots.lean --frames
--kinds`. E-A runs at retained 7 and 2^63, a misfit at n = 2, 3, closeQueue at 0, 1, 2 drains. A
finite conformance check over the frozen, statement-reviewed CostFrame bytes (sha pinned by the
wrapper), not a parametric proof. -/

def ph (i : Nat) : Phase := ⟨1000 + 10 * i, 2000 + 10 * i, 3000 + 10 * i⟩

def own (i : Nat) : Nat := 4000 + i

/-- `own@i` | `own16` | `<r>@i`, r = `released` (0) | `16` | `kept` (r = c) | `event` (field i's
own r); c and p must name the same field i. -/
def token : RegionEvent → String
  | .own b =>
    if b == 16 then "own16" else if 4000 ≤ b && b < 4100 then s!"own@{b - 4000}" else s!"own{b}"
  | .child c r p =>
    if c < 1000 || c ≥ 2000 || (c - 1000) % 10 != 0 || p != c + 2000 then s!"MIXED({c},{r},{p})"
    else
      let k := if r == 0 then "released" else if r == 16 then "16" else if r == c then "kept"
        else if r == c + 1000 then "event" else s!"r{r}"
      s!"{k}@{(c - 1000) / 10}"

def line (name : String) (es : List RegionEvent) : String :=
  s!"KINDS {name} " ++ " ".intercalate (es.map token)

def modelBatchX : ModelBatchPhases := ⟨own 0, ph 1, ph 2, ph 3, ph 4, ph 5, own 6⟩
def batchX : BatchPhases := ⟨own 0, ph 1, ph 2, ph 3, ph 4, ph 5, own 6⟩
def enqueueX (retained : Nat) : EnqueuePhases :=
  ⟨own 0, ph 1, ph 2, ph 3, retained, own 5, own 6, own 7⟩
def drainX : DrainPhases := ⟨own 0, ph 1, own 2, ph 3, own 4, own 5, ph 6, own 7⟩
def closeX : ClosePhases := ⟨own 0, ph 1, ph 2, own 3, ph 4, own 5, own 6⟩
def continueX : ContinuePhases := ⟨own 0, own 1, ph 2, ph 3, own 4, own 5, own 6⟩

/-- E-A's token = `enqueueAnalysis@i` iff it releases below 2^63 and keeps c at 2^63. -/
def enqueueLine (path : EnqueuePhases → List RegionEvent) (name : String) : String :=
  let small := (path (enqueueX 7)).map token
  let big := (path (enqueueX (2 ^ 63))).map token
  let parts (t : String) : String × String := ((t.splitOn "@").headD "", (t.splitOn "@").getD 1 "")
  let ks := (small.zip big).map fun (s, b) =>
    if s == b then s
    else if (parts s).1 == "released" && (parts b).1 == "kept" && (parts s).2 == (parts b).2 then
      s!"enqueueAnalysis@{(parts s).2}"
    else s!"{s}|{b}"
  let ks := if small.length == big.length then ks else ks ++ ["LENGTH"]
  s!"KINDS {name} " ++ " ".intercalate ks

/-- A misfit iteration's r = the new spine of the dropped prefix: 24 (n − 1) B at n = 2 and 3. -/
def misfitLine : String :=
  let r (n : Nat) := match misfitIteration n 1000 3000 with
    | .child _ r _ => r
    | .own _ => 0
  s!"KINDS modelDrainPrefix/misfit " ++
    (if r 2 == 24 && r 3 == 48 then "misfit" else s!"r{r 2}|r{r 3}")

def main : IO UInt32 := do
  IO.println (line "modelBatch/full" (modelBatchPath modelBatchX))
  IO.println (line "batch/full" (batchPath batchX))
  IO.println (line "apply/full" (batchPath batchX))
  IO.println (enqueueLine enqueuePath "enqueue/full")
  IO.println (enqueueLine cancelledPath "enqueue/cancelled")
  IO.println (line "drain/pure" (drainPath drainX))
  IO.println (line "drain/poisoned" (poisonedPath drainX))
  IO.println (line "drain/model" (modelDrainPath drainX))
  IO.println misfitLine
  IO.println (line "closeQueue/0" (closeQueueEvents []))
  IO.println (line "closeQueue/1" (closeQueueEvents [ph 1]))
  IO.println (line "closeQueue/2" (closeQueueEvents [ph 1, ph 2]))
  match closePaths closeX with
  | [m, n, p] =>
    IO.println (line "closeStore/model" m)
    IO.println (line "closeStore/nomodel" n)
    IO.println (line "closeStore/pending" p)
  | _ => IO.println "KINDS closeStore/SHAPE"
  IO.println (line "continueOperation/full" (continuePath continueX))
  return 0
