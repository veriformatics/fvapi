import FvapiProof.Store.Model.BindingBridge
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

@[simp] theorem catalogAtPrefixFrom (state : State) (operation : Nat) :
    Fvapi.Store.catalogAtPrefix (fromState state) operation = catalogAtPrefix state operation := by
  have projection (ref : LogicalRef) :
      (match fromLogicalRef ref with | .entry _ => true | _ => false) =
        (match ref with | .entry _ => true | _ => false) := by
    cases ref <;> rfl
  simp [FvapiProof.Store.TierB.catalogAtPrefix_listMeaning, catalogAtPrefix, fromState, fromEvent,
    ← List.map_take, List.flatMap_map, ← List.map_flatMap, List.countP_map,
    Function.comp_def]
  exact congrArg
    (fun predicate => List.countP predicate ((state.authority.take operation).flatMap Event.roots))
    (funext projection)

@[simp] theorem generationBoundaryFrom (state : State) (generation : Nat) :
    Fvapi.Store.generationBoundary (fromState state) generation =
      generationBoundary state generation := by
  simp [FvapiProof.Store.TierB.generationBoundary_listMeaning, generationBoundary, fromState,
      fromEvent,
    List.takeWhile_map, Function.comp_def]
  rfl

@[simp] theorem prefixGenerationFrom (state : State) (operation : Nat) :
    Fvapi.Store.prefixGeneration (fromState state) operation =
      prefixGeneration state operation := by
  simp [FvapiProof.Store.TierB.prefixGeneration_listMeaning, prefixGeneration, fromState, fromEvent,
    ← List.map_take, List.getLast?_map, Option.map_map, Function.comp_def]

@[simp] theorem fromStateGeneration (state : State) :
    (fromState state).generation = state.generation := rfl

@[simp] theorem fromStateCounters (state : State) :
    (fromState state).counters = fromCounters state.counters := rfl

@[simp] theorem basisDenotesFrom (basis : Basis) (state : State) :
    Fvapi.Store.BasisDenotes (fromBasis basis) (fromState state) ↔ BasisDenotes basis state := by
  simp only [Fvapi.Store.BasisDenotes, BasisDenotes, fromBasis, fromStateGeneration,
    fromStateCounters, fromCounters, catalogAtPrefixFrom, generationBoundaryFrom,
    prefixGenerationFrom]
  rfl

@[simp] theorem basisValidAtFrom (basis : Basis) (state : State) :
    (fromBasis basis).ValidAt (fromState state) ↔ basis.ValidAt state := by
  change (basis.store = state.store ∧ basis.decisionOperation = state.counters.operation ∧
    Fvapi.Store.BasisDenotes (fromBasis basis) (fromState state)) ↔ _
  rw [basisDenotesFrom]
  rfl

theorem basisInvalidFrom (state : State) (command : Command) :
    Fvapi.Store.basisInvalid (fromState state) (fromCommand command) ↔
      basisInvalid state command := by
  cases command with
  | lookup request =>
    change (¬ ((fromBasis request.basis).ValidAt (fromState state) ∧ _)) ↔ _
    rw [basisValidAtFrom]
    rfl
  | check request =>
    change (¬ ((fromBasis request.basis).ValidAt (fromState state) ∧ _)) ↔ _
    rw [basisValidAtFrom]
    rfl
  | semanticFailure request =>
    change (¬ ((fromBasis request.basis).ValidAt (fromState state) ∧ _)) ↔ _
    rw [basisValidAtFrom,
      prefixGenerationFrom state ((fromState state).counters.operation)]
    rfl
  | request | update | admit | issue | provision | noop => rfl

end FvapiProof.Store.Model
