import FvapiProof.Store.SurfaceDecision
import FvapiProof.Store.SurfaceBatch

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel FvapiSpec.Store.Formats

/-- Constructor/callback inverse; no observations or address choices are synthesized. -/
def nativeCheckedInput (input : CheckedInput) : Fvapi.Store.CheckedInput := {
  before := fromState input.before
  command := fromCommand input.command
  facts := fromFacts input.facts
  address := fun ref => Convert.recordBack (input.address (toLogicalRef ref))
  objects := fun key => Convert.sourceBack (input.objects (Convert.key key)) }

@[simp] theorem checkedInputSpecRoundTrip (input : CheckedInput) :
    Convert.checkedInput (nativeCheckedInput input) = input := by
  cases input with
  | mk before command facts address objects =>
    simp only [Convert.checkedInput, nativeCheckedInput, stateSpecRoundTrip,
      commandSpecRoundTrip, factsSpecRoundTrip]
    congr 1 <;> funext ref <;> simp

@[simp] theorem checkedInputNativeRoundTrip (input : Fvapi.Store.CheckedInput) :
    nativeCheckedInput (Convert.checkedInput input) = input := by
  cases input with
  | mk before command facts address objects =>
    simp only [Convert.checkedInput, nativeCheckedInput, stateRoundTrip,
      commandRoundTrip, factsRoundTrip]
    congr 1 <;> funext ref <;> simp

@[simp] theorem checkedInputsSpecRoundTrip (inputs : List CheckedInput) :
    (inputs.map nativeCheckedInput).map Convert.checkedInput = inputs := by
  induction inputs with
  | nil => rfl
  | cons input rest ih => simp only [List.map_cons, checkedInputSpecRoundTrip, ih]

def decisionResult (result : Except Fvapi.Store.DecisionError Fvapi.Store.Result) :
    Except DecisionError Result := (result.mapError decisionError).map toResult

/-- Both public fields delegate to production; typed proposals stay private. -/
def bindPublicFields (implementation : Fvapi.Store.OwnerPolicy) (base : PureSurface) :
    PureSurface :=
  { base with
    decide := fun hash input =>
      let decision := Fvapi.Store.decide implementation (Convert.hashBack hash)
        (nativeCheckedInput input)
      (decisionOutcome decision.outcome, decision.reads.map Convert.key)
    decideBatch := fun hash state inputs =>
      let batch := Fvapi.Store.decideBatch implementation (Convert.hashBack hash) (fromState state)
        (inputs.map nativeCheckedInput)
      (toState batch.state, batch.results.map decisionResult) }

theorem publicFieldsExactOfPrivateApply (implementation : Fvapi.Store.OwnerPolicy)
    (policy : OwnerPolicy) (base : PureSurface)
    (single : ∀ state command facts next result, state.Valid → facts.Valid →
      (privateApplyProjection implementation state command facts = (next, result) ↔
        Apply policy state command facts next result)) :
    ApplyExactFor policy (bindPublicFields implementation base) := by
  intro hash input result reads beforeValid factsValid
  have nativeBefore : (toState (nativeCheckedInput input).before).Valid := by
    simpa only [nativeCheckedInput, stateSpecRoundTrip] using beforeValid
  have nativeFacts : (toFacts (nativeCheckedInput input).facts).Valid := by
    simpa only [nativeCheckedInput, factsSpecRoundTrip] using factsValid
  have exact := decideExactOfPrivateApply implementation policy single (Convert.hashBack hash)
    (nativeCheckedInput input) nativeBefore nativeFacts result reads
  simpa only [bindPublicFields, FvapiProof.Store.Formats.hash_roundtrip_spec,
    checkedInputSpecRoundTrip] using exact

theorem publicBatchResultLength (implementation : Fvapi.Store.OwnerPolicy) (base : PureSurface)
    (hash : Hash) (state : State) (inputs : List CheckedInput) :
    ((bindPublicFields implementation base).decideBatch hash state inputs).2.length =
      inputs.length := by
  simp only [bindPublicFields, List.length_map]
  have lengths := decideBatchLengths implementation (Convert.hashBack hash) (fromState state)
    (inputs.map nativeCheckedInput)
  simpa only [List.length_map] using lengths.1

end FvapiProof.Store.Model
