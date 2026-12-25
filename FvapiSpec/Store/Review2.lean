import FvapiSpec.Store
import FvapiSpec.Store.Review1

/-! Round-2 domain/handoff witnesses; no whole-SurfaceConforms realization is inferred. -/
namespace FvapiSpec.Store.Review2

open Fvapi.Json
open Review1

def lawful : OwnerPolicy where
  lookup := fun _ _ => False
  check := fun _ _ => False
  workflow := fun _ _ _ => False
  admission := fun _ _ => False
  issuance := fun _ _ _ => False
  semanticFailure := fun _ _ => False
  provision := fun _ _ => False

theorem lawful_laws : lawful.Laws := by
  intro state old update allowed
  exact False.elim allowed

def genesis : State := { store := id '0', founder := "founder", generation := 0, counters := {} }

theorem genesis_valid : genesis.Valid := by
  simp [State.Valid, OpenMissHistoryUnique, OpenMissUnique, AuthorityExact, CausalBindings,
    logicalRefs, allocatedIds, rowIds, answerIds, currentRows, counterPairs, genesis, Hex,
    Review1.id, lowerHex, maxNumber, ScalarDenotes,
    Between]
  decide

def malformedFacts : Facts := ⟨0, [.candidate "x"]⟩

/-- The reviewer's malformed entropy is outside the same batch/single fact domain. -/
example : ¬ malformedFacts.Valid := by
  simp [Facts.Valid, malformedFacts, Hex]
  decide

example (input : CheckedInput) (same : input.facts = malformedFacts) :
    ¬ (∀ candidate ∈ [input], candidate.facts.Valid) := by
  simpa [same] using (show ¬ malformedFacts.Valid by
    simp [Facts.Valid, malformedFacts, Hex]; decide)

/-- The actual conformance predicate, not merely a helper, carries the per-input fact domain. -/
example (policy : OwnerPolicy) (surface : PureSurface) : BatchExactFor policy surface =
    (∀ hash state inputs next results, state.Valid → (∀ input ∈ inputs, input.facts.Valid) →
      (surface.decideBatch hash state inputs = (next, results) ↔
        PublicBatch policy hash state inputs next results)) := by
  rfl

def emptyWorld : World := { bytes := fun _ => none, records := fun _ => none }
def address : AddressMap := fun _ => ⟨.requestRecord, digest '0', 1⟩
def idle : CheckedInput := ⟨genesis, .noop "founder", ⟨0, []⟩, address, fun _ => .missing⟩

theorem no_empty_reachable (world : World) (reference : ObjectRef) :
    ¬ Reachable world [] reference := by
  intro reached
  induction reached with
  | root member => simp at member
  | child _ _ prior => exact prior

theorem empty_closure (hash : Hash) : ClosureValid hash emptyWorld [] := by
  refine ⟨[], by simp, ?_, by simp, fun _ => 0, ?_⟩
  · intro reference
    constructor
    · intro member; simp at member
    · intro reached; exact False.elim (no_empty_reachable emptyWorld reference reached)
  · simp

theorem idle_apply : Apply lawful genesis idle.command idle.facts genesis (.ok .noop) := by
  apply Apply.accepted (ids := ⟨none, none, []⟩)
  · intro error failure
    cases failure with
    | invalid bad =>
        have size : "founder".utf8ByteSize = 7 := by decide
        simp [idle, commandWellFormed, commandStructure, ScalarDenotes,
          Between, unreserved, lowerDigit, size] at bad
    | binding bad => simp [idle, callerBindings] at bad
    | basis bad => simp [idle, basisInvalid] at bad
    | owner bad => simp [idle, ownerAllowed] at bad
    | entropy bad => cases bad <;> simp_all [idle, needsRow, needsAnswer]
    | collision bad => cases bad <;> simp_all [idle, needsRow, needsAnswer]
    | overflow allocations success overflow =>
        cases success
        simp [OverflowField, counterPairs, genesis, maxNumber] at overflow
        obtain ⟨number, choices, tooLarge⟩ := overflow
        rcases choices with choice | choice | choice | choice | choice <;>
          obtain ⟨_, rfl⟩ := choice <;> omega
    | missingLookup equal _ _ => cases equal
    | missingCheck equal _ => cases equal
    | missingRow equal _ => cases equal
    | missingAdmissionRow equal _ _ => cases equal
    | rowCAS equal _ _ => cases equal
    | entryCAS equal _ => cases equal
    | admissionRowCAS equal _ _ _ => cases equal
    | duplicateEntry equal _ _ => cases equal
    | entryExhausted equal _ => cases equal
    | duplicateReceipt equal _ => cases equal
    | intent equal _ _ => cases equal
  · exact .none rfl rfl
  · exact .noop

theorem idle_construction (hash : Hash) : ConstructionValid hash idle genesis [] := by
  refine ⟨emptyWorld, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CacheWorld, cached, emptyWorld]
  · simpa [candidateRoots, idle, commandContext, commandValues, explicitReferences, genesis]
    using empty_closure hash
  · simp [idle, commandValues]
  · simp [idle, genesis]
  · simp [DeliveryEventExact, genesis]
  · intro reference reached
    exact False.elim (no_empty_reachable emptyWorld (.record reference)
      (by simpa [candidateRoots, idle, commandContext, commandValues, explicitReferences,
        genesis] using reached))
  · trivial
  · intro reference reached
    exact False.elim (no_empty_reachable emptyWorld (.record reference)
      (by simpa [candidateRoots, idle, commandContext, commandValues, explicitReferences,
        genesis] using reached))

theorem idle_public (hash : Hash) : PublicDecision lawful hash idle (.ok ⟨genesis, .noop⟩) [] := by
  apply PublicDecision.effect idle_apply
  · simpa [candidateRoots, idle, commandContext, commandValues, explicitReferences, genesis] using
      (VisitList.nil (hash := hash) (observed := idle.objects) (cache := []))
  · exact idle_construction hash

/-- A concrete nonempty, admissible checked batch under a lawful policy has its actual result.
This is the batch-domain non-vacuity witness, not the unproved whole-surface existence claim. -/
theorem lawful_batch_witness (hash : Hash) :
    lawful.Laws ∧ genesis.Valid ∧ (∀ input ∈ [idle], input.facts.Valid) ∧
      PublicBatch lawful hash genesis [idle] genesis [.ok .noop] := by
  refine ⟨lawful_laws, genesis_valid, ?_, ?_⟩
  · simp [idle, Facts.Valid, maxNumber]
  · apply PublicBatch.noEffects (next := genesis)
    · apply PublicSerial.accepted (input := idle) (effect := ⟨genesis, .noop⟩) (reads := [])
      · exact idle_public hash
      · exact .nil
    · rfl

def pending : PendingOperation := ⟨"batch", none, some 0, [id '1'], [0x7b, 0x7d]⟩
def point : PausePoint := ⟨"after.create_file", "current_temp", 1⟩
def created : Inode := ⟨41, 1, .regular, [0x41, 0x42, 0x43]⟩
def frozen : Persistence := {
  live := ⟨[created], []⟩
  files := [⟨41, none, [created]⟩]
  directories := []
  selector := ⟨false, none, none, false, false⟩
  root := 1
  parent := 2
  lock := 3 }
def pause : PausedMachine := ⟨1, point, pending, frozen⟩
def selected : Image := ⟨[⟨41, 1, .regular, [0x41]⟩], []⟩

example : AtPause frozen pending point 1 pause := by exact ⟨by decide, by decide, rfl⟩
example : ObservePause pause frozen := by rfl
example : (pause.frozen.files.map FileWindow.inode) = [41] := by rfl
example : ContinuePause pause 1 (.ok ⟨point, pending, frozen, true⟩) := by exact .resume rfl

/-- New inode41 is learned at the pause, then the tester chooses its one-byte prefix. -/
example : CrashPause pause 1 selected (.ok selected) := by
  apply CrashPause.crash rfl
  refine ⟨?_, ?_, by simp [pause, frozen], by simp [selected], by simp [SelectorCrashChoice,
    pause, frozen]⟩
  · intro window member
    simp [pause, frozen] at member
    subst window
    right
    refine ⟨⟨41, 1, .regular, [0x41]⟩, rfl, ?_⟩
    refine ⟨created, by simp [FileWindow.Values], rfl, rfl, rfl, by decide, ?_⟩
    intro index byte observed
    cases index with
    | zero => simp at observed; subst byte; exact Or.inr ⟨created, by simp [FileWindow.Values], rfl⟩
    | succ index => simp at observed
  · intro node member
    simp [selected] at member
    subst node
    exact ⟨⟨41, none, [created]⟩, by simp [pause, frozen], rfl⟩

end FvapiSpec.Store.Review2
