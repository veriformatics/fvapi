import FvapiRef.Store.CostInput
import Fvapi.Store.DevBudget
import Fvapi.Store.Seal
import FvapiRef.Store.CostJson
import FvapiRef.Store.Seal
import FvapiRef.Store.DevBudget

/-! E-A40 C2 probe (dev-only) for `input-probe.py`. `batch FOUNDER STORE_ID CLOCK HEADER OBJECTS`:
genesis as the driver's `init` (`sealGenesis`), each `OBJECTS/NNNN.KIND` file staged as the
driver's `stage` op does (`putBlob`; a record through `decodeRecord` + `putRecord`), selected =
genesis `selected` (exact for a session's first batch) ⇒ `inputCharge`'s parts, the decode-region
bound of HEADER (`valueHeld` + the `.ok` box) + its plant, and `DevBudget.retainedBytes` on the
same inputs. `value FILE`: the decode-region bound of FILE + its plant. `source M`: `sourceHeld M`
+ one `treeNode`. `genesis FOUNDER STORE_ID CLOCK`: the genesis object count (`selected`). Plant =
a string's characters alone, without its object: the decoder copies a string whole, so a plant that
only leaves out the growth slack of `strHeld` stays silent. -/

open Fvapi.Store Fvapi.Store.Cost

private def fmt (c : Charge) : String := s!"{c.bytes}:{c.objects}:{c.others}"

private def plantHeld : Fvapi.Json.Value → Charge := valueHeldWith fun u => ⟨0, 0, u⟩

/-- The decode region's bound on a decoded value (+ the `.ok` box) and its plant. -/
private def bounds (value : Fvapi.Json.Value) : String :=
  s!"decode bound={(valueHeld value + box1).bytes} plant={(plantHeld value + box1).bytes}"

private def commandsOf : Fvapi.Json.Value → List Fvapi.Json.Value
  | .obj members => match members.lookup "commands" with
    | some (.arr commands) => commands
    | _ => []
  | _ => []

private def stage (data : CandidateData) (kind : String) (bytes : Bytes) : IO CandidateData := do
  if kind == "blob" then
    match data.putBlob sha256 bytes with
    | .ok (next, _) => return next
    | .error _ => throw (IO.userError "input-probe: putBlob")
  let some k := kindOfName kind | throw (IO.userError s!"input-probe: kind {kind}")
  let .ok payload := decodeRecord k bytes | throw (IO.userError s!"input-probe: decode {kind}")
  match data.putRecord sha256 k payload with
  | .ok (next, _) => return next
  | .error _ => throw (IO.userError s!"input-probe: putRecord {kind}")

private def readValue (path : String) : IO Fvapi.Json.Value := do
  let .ok value := Fvapi.Json.decode (← IO.FS.readBinFile path)
    | throw (IO.userError s!"input-probe: decode {path}")
  return value

private def batchMode (founder store clock headerPath dir : String) : IO UInt32 := do
  let .ok root := sealGenesis founder sha256 store clock.toNat!
    | throw (IO.userError "input-probe: genesis")
  let names := ((← System.FilePath.readDir dir).map (·.fileName)).qsort (· < ·)
  let mut data := root.data
  for name in names do
    data ← stage data ((name.splitOn ".").getD 1 "") (← IO.FS.readBinFile (dir ++ "/" ++ name))
  let header ← readValue headerPath
  let commands := commandsOf header
  let keys := inputKeys data commands
  let selected := root.frozenSelected
  IO.println s!"input header={fmt (valueHeld header)} frame={fmt frameWrappers} \
    sources={fmt (sourcesHeld selected data keys)} refs={fmt (times keys.length refCharge)} \
    keys={keys.length} staged={names.size} genesis_selected={selected.length} \
    total={fmt (inputCharge selected data header commands)}"
  IO.println (bounds header)
  let legacy := DevBudget.retainedBytes sha256 selected data ⟨header, []⟩ commands
  IO.println s!"legacy retained={legacy}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["batch", founder, store, clock, header, dir] => batchMode founder store clock header dir
  | ["value", path] =>
    IO.println (bounds (← readValue path))
    return 0
  | ["source", m] =>
    IO.println s!"source held={(sourceHeld m.toNat!).bytes} node={treeNode.bytes}"
    return 0
  | ["genesis", founder, store, clock] =>
    let .ok root := sealGenesis founder sha256 store clock.toNat!
      | throw (IO.userError "input-probe: genesis")
    IO.println s!"genesis selected={root.frozenSelected.length}"
    return 0
  | _ =>
    IO.eprintln "usage: batch FOUNDER STORE_ID CLOCK HEADER OBJECTS | value FILE | source M | \
      genesis FOUNDER STORE_ID CLOCK"
    return 2
