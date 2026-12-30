import FvapiRef.Store.CostRegion
import FvapiRef.Store.CostRoots

/-! E-A40 v2.1 C8a-1 (consultant-47 § C8): each command-admission frame = its carry (held at
entry: the input carry μ, loans, a saved program) + C4 phase lists, one per full path. A phase
is a C4 child (c, r, p) whose r comes from a C1 row at its exact cut (`rootRetained`) where one
exists, else the cumulative default (`kept`) or a HOLD parameter (writer, program, forecast,
analysis evaluation). A frame exits along a full path, along a prefix of one + one response
interval, or by a stop inside a phase (a trap ends the process). A nested call (drain → batch
or loop, close → closeQueue → drain, continue → closeStore) is a child whose peak is the
callee's bound with no prelude. The path lists are bound to the code by review (C8a-2 = the IR
coverage map). No driver module imports this file. -/
namespace Fvapi.Store.Cost

/-- One phase = a C4 child: cumulative fresh bytes, retained at exit, peak. -/
structure Phase where
  cumulative : Nat
  retained : Nat
  peak : Nat

def Phase.event (x : Phase) : RegionEvent := .child x.cumulative x.retained x.peak

/-- Componentwise ≤ (a twin's bound plugged in for a HOLD phase). -/
def Phase.LE (x y : Phase) : Prop :=
  x.cumulative ≤ y.cumulative ∧ x.retained ≤ y.retained ∧ x.peak ≤ y.peak

/-- C1 rows M-A, M-F, E-P (continue), P-G: the cut releases the phase's fresh bytes. -/
def Phase.released (x : Phase) : RegionEvent :=
  .child x.cumulative (rootRetained .released 0 0) x.peak

/-- No justified release point (C1 P-A): r := c. -/
def Phase.kept (x : Phase) : RegionEvent := .child x.cumulative x.cumulative x.peak

/-- C1 row S: the schema check's `.ok` cell stays live as the frame's reset token. -/
def Phase.schema (x : Phase) : RegionEvent :=
  .child x.cumulative (rootRetained .schema 0 0) x.peak

/-- A one-field constructor cell: the parser's `Except` token a cancelled enqueue keeps across
`success` (C1 E-P's response exit), `closeQueue`'s `Except.ok` result. -/
def ctorCell : Nat := (ctor 1).bytes

def listMax : List Nat → Nat
  | [] => 0
  | x :: rest => max x (listMax rest)

/-- A frame's bound: its carry + the largest fold over its full paths, each closed by the
frame's largest response interval. -/
def frameBound (carry : Nat) (fulls : List (List RegionEvent)) (response : Nat) : Nat :=
  carry + listMax (fulls.map fun full => regionPeak (full ++ [.own response]))

/-- `modelBatch`: prelude · S · M-A analysis · M-P program · M-F forecast + reply check · W the
real run (`driveEvaluation`, builds its own response; a pause keeps the saved program = W's r). -/
structure ModelBatchPhases where
  prelude : Nat
  schema : Phase
  analysis : Phase
  program : Phase
  forecast : Phase
  run : Phase
  response : Nat

def modelBatchPath (x : ModelBatchPhases) : List RegionEvent :=
  [.own x.prelude, x.schema.schema, x.analysis.released, x.program.event,
    x.forecast.released, x.run.event]

/-- Pure `batch` + `apply` (+ the drain's nested batch, prelude 0): prelude · S · P-A analysis
(the resident set stays live across the writer) · W1 writer · P-G post guard · W2 render (+ seal)
+ response + reply sizing. -/
structure BatchPhases where
  prelude : Nat
  schema : Phase
  analysis : Phase
  writer : Phase
  guard : Phase
  finish : Phase
  response : Nat

def batchPath (x : BatchPhases) : List RegionEvent :=
  [.own x.prelude, x.schema.schema, x.analysis.kept, x.writer.event, x.guard.released,
    x.finish.event]

/-- `enqueue`: prelude · S · E-P parse · E-A admission analysis (its retained value `retained`
decides the row: a scalar below 2^63 is released) · reply reservation · ticket + queue append
(queue input: E-A40's separate bound) · response; cancelled: E-P keeps its 16 B token. -/
structure EnqueuePhases where
  prelude : Nat
  schema : Phase
  parse : Phase
  analysis : Phase
  retained : Nat
  reply : Nat
  ticket : Nat
  response : Nat

def enqueuePath (x : EnqueuePhases) : List RegionEvent :=
  [.own x.prelude, x.schema.schema, x.parse.released,
    .child x.analysis.cumulative
      (rootRetained .enqueueAnalysis x.retained x.analysis.cumulative) x.analysis.peak,
    .own x.reply, .own x.ticket]

def cancelledPath (x : EnqueuePhases) : List RegionEvent :=
  [.own x.prelude, x.schema.schema, .child x.parse.cumulative ctorCell x.parse.peak]

def enqueuePaths (x : EnqueuePhases) : List (List RegionEvent) := [enqueuePath x, cancelledPath x]

/-- `drain`: pure = prelude · S · D-P (prefix spine + reply sum + synthesized header) · the
nested batch · settle + response; poisoned = unavailable results in place of the batch; model =
prelude · S · the loop child (its carry₀ = the selected spine, counted there alone). -/
structure DrainPhases where
  prelude : Nat
  schema : Phase
  prefixBytes : Nat
  nested : Phase
  poisoned : Nat
  settle : Nat
  loop : Phase
  response : Nat

def drainPath (x : DrainPhases) : List RegionEvent :=
  [.own x.prelude, x.schema.schema, .own x.prefixBytes, x.nested.event, .own x.settle]

def poisonedPath (x : DrainPhases) : List RegionEvent :=
  [.own x.prelude, x.schema.schema, .own x.prefixBytes, .own x.poisoned, .own x.settle]

def modelDrainPath (x : DrainPhases) : List RegionEvent :=
  [.own x.prelude, x.schema.schema, x.loop.event]

def drainPaths (x : DrainPhases) : List (List RegionEvent) :=
  [drainPath x, poisonedPath x, modelDrainPath x]

/-- The model drain's misfit iteration (C1 D-I, up to the self-call): r = the new spine of the
shorter prefix. -/
def misfitIteration (n cumulative peak : Nat) : RegionEvent :=
  .child cumulative (rootRetained .misfit n 0) peak

/-- `closeQueue`'s fold: its drains (no release claimed between them) + its result cell. -/
def closeQueueEvents (drains : List Phase) : List RegionEvent :=
  drains.map Phase.event ++ [.own ctorCell]

/-- `closeStore`: prelude · S · the closeQueue child · target · W_close (model) | target (no
model) | nothing more (paused: that drain's reply answers). -/
structure ClosePhases where
  prelude : Nat
  schema : Phase
  queue : Phase
  target : Nat
  closing : Phase
  pending : Nat
  response : Nat

def closePaths (x : ClosePhases) : List (List RegionEvent) :=
  [[.own x.prelude, x.schema.schema, x.queue.event, .own x.target, x.closing.event],
    [.own x.prelude, x.schema.schema, x.queue.event, .own x.target],
    [.own x.prelude, x.schema.schema, x.queue.event, .own x.pending]]

/-- `continue`: prelude · setup (paused-machine record, pending metadata, machine) · W′ the
resumed run · finish (a paused close's nested closeStore, else 0) · nested response · reply. -/
structure ContinuePhases where
  prelude : Nat
  setup : Nat
  resumed : Phase
  finish : Phase
  nested : Nat
  reply : Nat
  response : Nat

def continuePath (x : ContinuePhases) : List RegionEvent :=
  [.own x.prelude, .own x.setup, x.resumed.event, x.finish.event, .own x.nested, .own x.reply]

end Fvapi.Store.Cost
