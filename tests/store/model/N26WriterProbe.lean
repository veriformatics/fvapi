import Fvapi.Store.DevModel
import FvapiRef.Store.DevProtocol
import FvapiRef.Store.ObservePage

/-! SW-N26s checkpoint 2 (contract v2.4 Writer): the streamed writers into a recording sink.
`DevProtocol.writeFrameStreamed` (values) against `DevProtocol.writeFrame` (the frozen writer),
`ObservePage.write` (pages: `ObserveEmit.drainTo`) against `writeFrame` of the frozen page reply
(`FramePlan.denote`) and `drainTo` over synthetic line + body pieces against their steps' bytes.
On success the concatenated bytes are equal and every block write (a value's header block, every
`drainTo` write) holds at most `blockBytes`. An inline reply (`ObserveReply.Reply.write`) hands some
values over whole: its writes hold fewer than `blockBytes` bytes before the last of them, and those
values keep their size while the reply grows 100 times. On a fault sink (write call i throws, or
the flush throws) the writer throws, the accepted bytes = a prefix of the full bytes and no call
follows the fault. Red on the unfixed writers (a block reached blockBytes - 1 + one step). rc 0 =
every case passed, 1 = a failure. -/

open Fvapi.Store Fvapi.Json

namespace N26WriterProbe

/-- A recording sink: each call's bytes (`true` = a `putStr` line) + optional faults. -/
structure Sink where
  calls : IO.Ref (Array (Bool × ByteArray))
  failAt : Option Nat
  failFlush : Bool

def Sink.new (failAt : Option Nat := none) (failFlush : Bool := false) : IO Sink := do
  return { calls := ← IO.mkRef #[], failAt, failFlush }

def Sink.record (s : Sink) (line : Bool) (b : ByteArray) : IO Unit := do
  if s.failAt == some (← s.calls.get).size then throw (IO.userError "probe: write fault")
  s.calls.modify (·.push (line, b))

def Sink.stream (s : Sink) : IO.FS.Stream where
  flush := if s.failFlush then throw (IO.userError "probe: flush fault") else pure ()
  read _ := pure ByteArray.empty
  write b := s.record false b
  getLine := pure ""
  putStr str := s.record true str.toUTF8
  isTty := pure false

def concat (calls : Array (Bool × ByteArray)) : ByteArray :=
  calls.foldl (fun acc c => acc ++ c.2) ByteArray.empty

/-- A run: its calls + whether the writer threw. -/
def run (s : Sink) (act : IO.FS.Stream → IO Unit) : IO (Array (Bool × ByteArray) × Bool) := do
  let threw ← tryCatch (act s.stream *> pure false) (fun _ => pure true)
  return (← s.calls.get, threw)

/-- Every block write holds at most `blockBytes` (`putStr` lines exempt). -/
def blocksOk (calls : Array (Bool × ByteArray)) : Bool :=
  calls.all fun c => c.1 || Nat.ble c.2.size DevProtocol.blockBytes

partial def allSteps (ps : List ObserveEmit.Piece) (acc : ByteArray) : ByteArray :=
  match ObserveEmit.step ps with
  | none => acc
  | some (b, rest) => allSteps rest (acc ++ b)

structure Tally where
  cases : Nat := 0
  failed : Nat := 0
  skipped : Nat := 0

def tally (t : IO.Ref Tally) (ok : Bool) : IO Unit :=
  t.modify fun x => { x with cases := x.cases + 1, failed := x.failed + (if ok then 0 else 1) }

/-- One success case: the writer's bytes = `expected`, every block bounded. -/
def check (t : IO.Ref Tally) (name : String) (expected : ByteArray)
    (act : IO.FS.Stream → IO Unit) : IO Unit := do
  let (calls, threw) ← run (← Sink.new) act
  let equal := (concat calls).toList == expected.toList
  let ok := !threw && equal && blocksOk calls
  tally t ok
  unless ok do
    let big := (calls.filter fun c => !c.1 && Nat.blt DevProtocol.blockBytes c.2.size).size
    IO.println s!"n26-wr FAIL {name}: threw={threw} equal={equal} oversized={big}"

/-- Faults: write call i throws for each i below the success run's call count; then the flush. -/
def faults (t : IO.Ref Tally) (name : String) (expected : ByteArray)
    (act : IO.FS.Stream → IO Unit) : IO Unit := do
  let (full, _) ← run (← Sink.new) act
  for i in [0:full.size] do
    let (calls, threw) ← run (← Sink.new (some i)) act
    let ok := threw && calls.size == i && (concat calls).toList.isPrefixOf expected.toList
    tally t ok
    unless ok do IO.println s!"n26-wr FAIL {name} fault@{i}: threw={threw} calls={calls.size}"
  let (calls, threw) ← run (← Sink.new none true) act
  let ok := threw && (concat calls).toList == expected.toList
  tally t ok
  unless ok do IO.println s!"n26-wr FAIL {name} flush-fault: threw={threw}"

/-- The frozen writer's bytes for a header + attachments. -/
def frozen (header : Value) (atts : List DevProtocol.Attachment) : IO ByteArray := do
  let (calls, _) ← run (← Sink.new) fun o => DevProtocol.writeFrame o header atts
  return concat calls

def pad (n : Nat) : String := String.ofList (List.replicate n 'a')

/-- Escapes + multi-byte characters: quote, backslash, é, an emoji, U+0001, U+001F. -/
def tricky : String :=
  "\"\\é😀" ++ String.singleton (Char.ofNat 1) ++ String.singleton (Char.ofNat 31)

def member (i : Nat) : String × Value :=
  (s!"m{i}", if i % 3 == 0 then .int (-(9223372036854775807 : Int))
    else if i % 3 == 1 then .arr [.int 4611686018427387904, .bool true] else .str "x")

def valueHeaders : List (String × Value) :=
  [("empty", Value.object [])] ++
  (List.range 600).map (fun n => (s!"plain-{n}", Value.object [("k", .str (pad n))])) ++
  (List.range 300).map (fun n =>
    (s!"escaped-{n}", Value.object [("k", .str (pad n ++ tricky ++ pad 3 ++ tricky))])) ++
  (List.range 260).map (fun n =>
    (s!"members-{n}", Value.object (("p", .str (pad n)) :: (List.range 40).map member)))

def valueCases (t : IO.Ref Tally) : IO Unit := do
  for (name, h) in valueHeaders do
    check t name (← frozen h []) fun o => DevProtocol.writeFrameStreamed o h []

/-- A held acknowledgment source (no model): tickets of one width. -/
def ackSource (n : Nat) : DevTransfer.ObsSource :=
  { machine := none
    acks := Hist.ofList ((List.range n).map fun i =>
      (⟨DevTransfer.hex32 (1099511627776 + i), 1⟩ : Acknowledgment))
    accepted := []
    live := 0
    stable := 0
    liveParts := 0
    stableParts := 0 }

def pageCases (t : IO.Ref Tally) : IO Unit := do
  let n := 1500
  let src := ackSource n
  let id := DevTransfer.hex32 1
  for p in [0, 1, 300, 533, 1024, 1499, 1500] do
    for c in [16777216, 32768, 4096, 300] do
      match ObservePage.sourceRowsPlan src id "acknowledgments" 65536 n p c with
      | none => t.modify fun x => { x with skipped := x.skipped + 1 }
      | some pp =>
        let (header, atts) := (ObservePage.FramePlan.page pp).denote
        check t s!"page-{p}-{c}" (← frozen header atts) fun o => ObservePage.write o (.page pp)

def synthCases (t : IO.Ref Tally) : IO Unit := do
  for pre in [0, 1, 39, 255, 256] do
    for m in [0, 1, 255, 256, 257, 511, 512, 513, 600, 1000] do
      let line : ByteArray := ⟨(List.replicate pre (0x30 : UInt8)).toArray⟩
      let pieces : List ObserveEmit.Piece :=
        [.raw line, .body ⟨⟨Array.replicate m (0x41 : UInt8)⟩, 0⟩ m, .raw "7\n".toUTF8]
      check t s!"synth-{pre}-{m}" (allSteps pieces .empty) fun o => ObserveEmit.drainTo o pieces

def faultCases (t : IO.Ref Tally) : IO Unit := do
  let h := Value.object [("k", .str (pad 700 ++ tricky)), ("n", .int 12345)]
  faults t "value" (← frozen h []) fun o => DevProtocol.writeFrameStreamed o h []
  let pieces : List ObserveEmit.Piece :=
    [.raw "12\n".toUTF8, .body ⟨⟨Array.replicate 900 (0x42 : UInt8)⟩, 0⟩ 900]
  faults t "pieces" (allSteps pieces .empty) fun o => ObserveEmit.drainTo o pieces

/-- The largest piece a producer hands the writer whole. -/
partial def widest (n : Nat) : Blocks → Nat
  | .done => n
  | .byte _ rest => widest (max n 1) (rest ())
  | .bytes b rest => widest (max n b.size) (rest ())
  | .value v rest => widest (max n (print v).size) (rest ())
  | .slice _ _ _ rest => widest (max n 1) (rest ())

/-- One inline reply: its bytes = the frozen writer's; every write < `blockBytes` + the largest
whole piece. Returns that piece's size + the reply's. -/
def inlineCase (t : IO.Ref Tally) (name : String) (reply : Option ObserveReply.Inline) :
    IO (Nat × Nat) := do
  let some r := reply
    | do
      tally t false
      IO.println s!"n26-wr FAIL {name}: no inline reply"
      return (0, 0)
  let whole := widest 0 r.frame.2
  let expected ← frozen r.denote.1 r.denote.2
  let (calls, threw) ← run (← Sink.new) fun o => ObserveReply.Reply.write o (.inline r)
  let largest := calls.foldl (fun n c => max n c.2.size) 0
  let equal := (concat calls).toList == expected.toList
  let ok := !threw && equal && Nat.blt largest (DevProtocol.blockBytes + whole)
  tally t ok
  IO.println s!"n26-wr inline {name}: bytes={expected.size} largest write={largest} whole={whole}"
  unless ok do IO.println s!"n26-wr FAIL {name}: threw={threw} equal={equal}"
  return (whole, expected.size)

/-- A machine holding `n` equal events, `counts` counter rows + one `bytes`-byte file. -/
def machine (n counts bytes : Nat) : ModelIO.Machine :=
  let event := Value.object [("call", .str "write"), ("seq", .int 1), ("role", .str "store")]
  let parent : Inode := ⟨0, 1, .directory, .empty⟩
  let file : Inode := ⟨2, 1, .regular, ⟨Array.replicate bytes 0x61⟩⟩
  let image : Persistence := { ModelIO.freshParent with
    live := ⟨[parent, file], [⟨0, "f", 2⟩]⟩
    files := [⟨0, some parent, []⟩, ⟨2, some file, []⟩] }
  let events := Array.replicate n event
  { (ModelIO.fresh 65536 16777216 65536 [] : ModelIO.Machine) with
    persistence := ModelTables.Tables.ofPersistence image
    events
    eventBytes := (print (.arr events.toList)).size
    counts := (List.range counts).map fun i => ⟨s!"call{i}", "store", 1, 1, 0⟩ }

def stopped (m : ModelIO.Machine) (tickets : Nat) : Option ObserveReply.Inline :=
  if fits : ObserveSize.fitsCut m = true then
    some ⟨m, fits, some ⟨"init", 1, ⟨"before.open", "store", 1⟩,
      [("op", .str "init"), ("phase", .str "running")],
      (List.range tickets).map fun i => DevTransfer.hex32 (i + 1)⟩⟩
  else none

def inlineCases (t : IO.Ref Tally) : IO Unit := do
  let fresh := ObserveReply.observe (ModelIO.fresh 65536 16777216 65536 [])
  discard <| inlineCase t "fresh" fresh
  let (counts, _) ← inlineCase t "counts" (ObserveReply.observe (machine 4 40 10))
  -- One value over a block, else the inline bound says no more than the paged one.
  tally t (Nat.blt DevProtocol.blockBytes counts)
  for (name, small, large) in [
      ("events", ObserveReply.observe (machine 4 2 10), ObserveReply.observe (machine 40000 2 10)),
      ("body", ObserveReply.observe (machine 4 2 1000), ObserveReply.observe (machine 4 2 4000000)),
      ("stop", stopped (machine 4 2 10) 4, stopped (machine 4 2 10) 40000)] do
    let (whole, size) ← inlineCase t s!"{name}-small" small
    let (whole', size') ← inlineCase t s!"{name}-large" large
    let ok := Nat.ble (100 * size) size' && Nat.ble whole' (whole + 8)
    tally t ok
    unless ok do IO.println s!"n26-wr FAIL {name}: whole {whole} → {whole'}, reply {size} → {size'}"
  let some r := fresh | return
  faults t "inline" (← frozen r.denote.1 r.denote.2) fun o =>
    ObserveReply.Reply.write o (.inline r)

def main : IO UInt32 := do
  let t ← IO.mkRef ({} : Tally)
  valueCases t
  pageCases t
  synthCases t
  faultCases t
  inlineCases t
  let x ← t.get
  IO.println s!"n26-wr cases={x.cases} skipped={x.skipped} failed={x.failed}"
  return if x.failed == 0 then 0 else 1

end N26WriterProbe

def main : IO UInt32 := N26WriterProbe.main
