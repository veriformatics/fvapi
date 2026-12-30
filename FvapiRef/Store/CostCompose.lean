import FvapiRef.Store.CostTyped

/-! E-A40 slice 2b: composition over a FIFO prefix of request tickets (sheet §4). Each ticket's
closed bound reads the state through a `Summary` alone; one growth transformer covers every
outcome of a ticket (created: +1 origin, +1 revision, + audit + authority event; replay: audit +
event; rejection: nothing), so folding it from the basis summary bounds every actual predecessor
outcome sequence without re-analysis at drain. -/

namespace Fvapi.Store.Cost

/-- The state dimensions `requestBound` reads. -/
structure Summary where
  origins : Nat
  answers : Nat
  revisions : Nat
  size : Nat
  attempts : Nat
  deriving DecidableEq, Repr

def summary (s : State) : Summary :=
  ⟨s.origins.length, s.answers.length, s.revisions.length, stateSize s,
    attemptCells s.revisions.newest⟩

/-- Componentwise order. -/
instance : LE Summary :=
  ⟨fun a b => a.origins ≤ b.origins ∧ a.answers ≤ b.answers ∧ a.revisions ≤ b.revisions ∧
    a.size ≤ b.size ∧ a.attempts ≤ b.attempts⟩

/-- `requestBound` over a summary. -/
def requestBoundOf (σ : Summary) (context : Context) (intent : Intent) (key : Option String)
    (facts : Facts) : Nat :=
  (factsCharge facts).objects + (wellFormedCharge context intent key).objects +
    6 * σ.origins + σ.answers + σ.revisions + σ.size + σ.attempts + tapeChars facts.entropy + 140

/-- One request ticket's largest state growth over all of its outcomes. -/
def requestGrowth (σ : Summary) : Summary :=
  ⟨σ.origins + 1, σ.answers, σ.revisions + 1, σ.size + 4, σ.attempts⟩

/-- A queued request: context, intent, idempotency key and its fact tape. -/
abbrev RequestTicket := Context × Intent × Option String × Facts

/-- The folded prefix envelope from a basis summary. -/
def prefixBound : Summary → List RequestTicket → Nat
  | _, [] => 0
  | σ, (context, intent, key, facts) :: rest =>
    requestBoundOf σ context intent key facts + prefixBound (requestGrowth σ) rest

/-- The charged sequential execution: each ticket on its predecessor's actual next state. -/
def runTwin (policy : OwnerPolicy) : State → List RequestTicket → State × Nat
  | s, [] => (s, 0)
  | s, (context, intent, key, facts) :: rest =>
    let twin := typedRequestTwin policy s context intent key facts
    let (final, total) := runTwin policy twin.1.1 rest
    (final, twin.2.objects + total)

end Fvapi.Store.Cost
