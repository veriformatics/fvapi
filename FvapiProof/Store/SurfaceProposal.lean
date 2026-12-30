import FvapiProof.Store.SurfacePrivate
import FvapiProof.Store.Model.TransitionBridge
import Fvapi.Store.Apply

open private Fvapi.Store.propose from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

theorem proposeOfSuccess {state next : State} {facts : Facts} {ids : Selection}
    {command : Command} {result : Result} (success : Success state facts ids command next result) :
    Fvapi.Store.propose (fromState state) (fromCommand command) (fromFacts facts)
      (fromSelection ids) = .ok (fromState next, fromResult result) := by
  cases success <;> subst_vars <;>
    simp_all [Fvapi.Store.propose, Fvapi.Store.require, fromCommand, fromFacts,
      fromSelection, fromResult, fromLookup, fromCheck, fromUpdate, fromAdmission,
      fromSemanticFailure, fromAnswer, fromAnswerResult, fromCheckVerification,
      fromOriginKind, fromRowState, requestReplay]
  all_goals
    simp_all [Functor.map, Bind.bind, Pure.pure, fromContext, fromActor, fromOrigin, fromState,
      fromCounters, fromRow, Function.comp_def]
  all_goals first | rfl | skip
  case requestNew context intent key id rowId absent =>
    cases key <;> simp_all [Except.map]
  case check request id answerId =>
    cases request.verification <;> simp_all [Except.map]
  case admit request rows joined =>
    rcases joined with ⟨none, empty⟩ | ⟨id, ⟨expected, some⟩, old, latest, equal⟩
    · subst rows
      simp_all [Except.pure, fromEntry]
    · subst rows
      simp_all [Except.map]
      cases request.attempt <;> simp [fromRow, fromEntry, fromRowState, List.map_append]

end FvapiProof.Store.Model
