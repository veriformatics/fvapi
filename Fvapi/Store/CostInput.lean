import Fvapi.Store.Candidates
import Fvapi.Store.TraversalFast
import Fvapi.Store.CostJson
import Fvapi.Store.CostTree
import Std.Data.HashSet

/-! E-A40 C2 μ-unit input charge: what an active batch carries in at entry — the decoded frame
header (commands = its sub-values: aliases, never copies), each referenced non-resident staged
source (its `List UInt8` backing + its staging-map entry) and the E-A19 reference overhead per
observed key. Per JSON node the charge is the columnwise max of the decoder-held μ (`CostJson`
layout; strings at the push model's capacity bound) and the legacy `DevBudget.retainedBytes`
constant, so it bounds both. Decode transients (they die inside `readFrame`), queue input,
unreferenced fixture staging (A46.S) and resident selected bytes stay outside; evaluation
allocations (decoded copies, walks, generated sources) belong to the twins. Native controls:
`tests/store/model/input-probe.py`; theorems: `FvapiProof/Store/CostInput.lean`. -/

namespace Fvapi.Store.Cost

open Fvapi.Json

/-- A decoded string of `u` UTF-8 bytes: one string object, capacity ≤ 2·(size + 5) with size =
`u` + the NUL (`push` from the shared `""`; `""` itself stays the shared literal). -/
def strHeld (u : Nat) : Charge := stringObj (2 * (u + 6))

/-- A big integer (2^31 ≤ |n| ≤ 2^53 − 1, the decoder's cap): `mpz_object` (24 B, constructor
path) + ≤ 2 limbs (libc). -/
def bigHeld : Charge := ⟨1, 1, 40⟩

/-- A node at the legacy 24 B: ≥ its μ (0 for the boxed `null`, 16 for a constructor). -/
def small (objects : Nat) : Charge := ⟨objects, 0, 24⟩

mutual
/-- Held charge of a decoded value, strings charged by `str` (`valueHeld` = `strHeld`). -/
def valueHeldWith (str : Nat → Charge) : Value → Charge
  | .null => small 0
  | .bool _ => small 1
  | .int n => if n.natAbs ≤ 2147483647 then small 1 else box1 + bigHeld
  | .str s => box1 + str s.utf8ByteSize
  | .arr xs => small 1 + valuesHeldWith str xs
  | .obj ms => small 1 + membersHeldWith str ms

/-- Per element: its list cell + its value. -/
def valuesHeldWith (str : Nat → Charge) : List Value → Charge
  | [] => {}
  | v :: vs => cell + valueHeldWith str v + valuesHeldWith str vs

/-- Per member: its list cell, the member `Prod`, the key string + its value. -/
def membersHeldWith (str : Nat → Charge) : List (String × Value) → Charge
  | [] => {}
  | (k, v) :: ms => cell + pair + str k.utf8ByteSize + valueHeldWith str v + membersHeldWith str ms
end

def valueHeld : Value → Charge := valueHeldWith strHeld

/-- A staged source of `m` bytes in `CandidateData.objects`: its `List UInt8` cells (boxed
`UInt8` ⇒ 24 B per byte), the map node, the `ObjectAddress` pair and the 64-char hex digest at
push capacity 2·(65 + 5). -/
def sourceHeld (m : Nat) : Charge := times m cell + treeNode + pair + stringObj 140

/-- E-A19 reference overhead per observed key = the legacy constant (a coefficient, no
allocation). -/
def refCharge : Charge := ⟨0, 0, 128⟩

/-- `Frame` + `some` + `.ok` around a read header. -/
def frameWrappers : Charge := pair + box1 + box1

/-- `DevBudget.retainedBytes`' first-occurrence dedup step (hash-set membership). -/
def dedupStep (acc : List ObjectKey × Std.HashSet ObjectKey) (key : ObjectKey) :
    List ObjectKey × Std.HashSet ObjectKey :=
  if acc.2.contains key then acc else (key :: acc.1, acc.2.insert key)

/-- The legacy counter's observed keys (`DevBudget.retainedBytes`' fold): per command the
closure of its references over `data`, first-occurrence dedup, then across commands. -/
def inputKeys (data : CandidateData) (commands : List Value) : List ObjectKey :=
  let perCommand := commands.map fun command =>
    ((references command).flatMap fun reference =>
      (visitList sha256 data.observe [] [reference]).2).eraseDups
  (perCommand.flatten.foldl dedupStep ([], {})).1.reverse

/-- Referenced non-resident staged sources, each key once. -/
def sourcesHeld (selected : List ObjectKey) (data : CandidateData) (keys : List ObjectKey) :
    Charge :=
  let resident : Std.HashSet ObjectKey := Std.HashSet.ofList selected
  sum (keys.map fun key =>
    if resident.contains key then {} else
      match data.observe key with
      | .bytes bytes => sourceHeld bytes.length
      | _ => {})

/-- The batch reservation's carried input over the pre-batch staged `data` (computable
preaccept): wrappers + header + referenced non-resident sources + reference overhead. -/
def inputCharge (selected : List ObjectKey) (data : CandidateData) (header : Value)
    (commands : List Value) : Charge :=
  let keys := inputKeys data commands
  frameWrappers + valueHeld header + sourcesHeld selected data keys + times keys.length refCharge

end Fvapi.Store.Cost
