import FvapiProof.Serve.Access
import FvapiProof.Serve.Reply
import FvapiProof.Serve.Routes
import FvapiProof.Serve.Step

/-! A request is judged + run as the reviewed text tells it, with the calls that it tells of. -/
namespace FvapiProof.Serve

open Fvapi.Http Fvapi.Json Fvapi.Serve
open Fvapi.Wire hiding Bytes Verdict
open FvapiSpec.Serve

variable {hash : Fvapi.Store.Hash} {house : String × String} {script : Script}

/-! ## The verdict -/

theorem admit_run (head : Head) (length : Nat) (founder : Option Founder) (calls : List Call) :
    (admit (scripted script) head length founder).run calls =
      match find head with
      | none => (.refused { reply := nowhere, code := "unknown_route" }, calls)
      | some (route, captures) =>
        match early route (queryOf head.target).toByteArray length with
        | some failure => (.refused (send route (refusal route failure)), calls)
        | none => (if script.room then
              .admitted ⟨route, captures, (queryOf head.target).toByteArray, founder⟩
            else .refused (send route (refusal route .busy)),
          calls ++ [.room (needOf route length)]) := by
  unfold admit
  cases find head with
  | none => rfl
  | some made =>
    obtain ⟨route, captures⟩ := made
    dsimp only
    cases early route (queryOf head.target).toByteArray length with
    | some failure => rfl
    | none =>
      cases room : script.room <;> simp [scripted, StateT.run, bind, StateT.bind, modify,
        modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, room]

theorem judge_run (head : Head) (length : Nat) :
    (judge hash house (scripted script) head length).run [] =
      if head.method = ascii "GET" ∧ pathOf head.target = ascii "/v1/health" then
        (admit (scripted script) head length none).run []
      else match grant hash house script.file head with
        | none => (.refused { reply := nobody, code := "unauthorized" }, [.file])
        | some founder => (admit (scripted script) head length (some founder)).run [.file] := by
  unfold judge
  split
  · rfl
  · cases found : grant hash house script.file head <;>
      simp [scripted, StateT.run, bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, StateT.pure, found]

theorem judge_entered {head : Head} {path : Bytes} {founder : Option Founder}
    {calls : List Call} (length : Nat) (same : pathOf head.target = path)
    (enters : Enters hash house script head path founder calls) :
    (judge hash house (scripted script) head length).run [] =
      (admit (scripted script) head length founder).run calls := by
  subst same
  rw [judge_run]
  cases enters with
  | health get path => rw [ite_eq_left ⟨get, path⟩]
  | founder no granted => rw [ite_eq_right no, grant_iff.mpr granted]

theorem judges_run {head : Head} {length : Nat} {verdict : Verdict} {calls : List Call}
    (judges : Judges hash house script head length verdict calls) :
    (judge hash house (scripted script) head length).run [] = (verdict, calls) := by
  cases judges with
  | nobody parts no none =>
    obtain ⟨rfl, rfl⟩ := splits parts
    rw [judge_run, ite_eq_right no]
    cases found : grant hash house script.file head with
    | none => rfl
    | some founder => exact (none founder (grant_iff.mp found)).elim
  | nowhere parts enters finds =>
    obtain ⟨rfl, rfl⟩ := splits parts
    rw [judge_entered length rfl enters, admit_run, find_iff.mpr finds]
  | early parts enters finds first sends =>
    obtain ⟨rfl, rfl⟩ := splits parts
    rw [judge_entered length rfl enters, admit_run, find_iff.mpr finds]
    dsimp only
    rw [early_iff.mpr first]
    dsimp only
    rw [(send_iff ..).mp sends]
  | full parts enters finds first room sends =>
    obtain ⟨rfl, rfl⟩ := splits parts
    rw [judge_entered length rfl enters, admit_run, find_iff.mpr finds]
    dsimp only
    rw [early_iff.mpr first, room, (send_iff ..).mp sends]
    rfl
  | admitted parts enters finds first room =>
    obtain ⟨rfl, rfl⟩ := splits parts
    rw [judge_entered length rfl enters, admit_run, find_iff.mpr finds]
    dsimp only
    rw [early_iff.mpr first, room]
    rfl

theorem judges_there (head : Head) (length : Nat) :
    ∃ verdict calls, Judges hash house script head length verdict calls := by
  have parts := splits_own head.target
  have entered : (∃ founder calls, Enters hash house script head (pathOf head.target) founder
      calls) ∨ ¬(head.method = ascii "GET" ∧ pathOf head.target = ascii "/v1/health") ∧
        ∀ founder, ¬Granted hash house script.file head founder := by
    by_cases health : head.method = ascii "GET" ∧ pathOf head.target = ascii "/v1/health"
    · exact .inl ⟨_, _, .health health.1 health.2⟩
    · by_cases granted : ∃ founder, Granted hash house script.file head founder
      · obtain ⟨founder, granted⟩ := granted
        exact .inl ⟨_, _, .founder health granted⟩
      · exact .inr ⟨health, fun founder own => granted ⟨founder, own⟩⟩
  rcases entered with ⟨founder, calls, enters⟩ | ⟨no, none⟩
  · cases found : find head with
    | none => exact ⟨_, _, .nowhere parts enters (find_iff.mp found)⟩
    | some made =>
      obtain ⟨route, captures⟩ := made
      have finds := find_iff.mp found
      cases first : early route (queryOf head.target).toByteArray length with
      | some failure =>
        exact ⟨_, _, .early parts enters finds (early_iff.mp first) ((send_iff ..).mpr rfl)⟩
      | none =>
        cases room : script.room with
        | false =>
          exact ⟨_, _, .full parts enters finds (early_iff.mp first) room ((send_iff ..).mpr rfl)⟩
        | true => exact ⟨_, _, .admitted parts enters finds (early_iff.mp first) room⟩
  · exact ⟨_, _, .nobody parts no none⟩

theorem judge_iff {head : Head} {length : Nat} {verdict : Verdict} {calls : List Call} :
    (judge hash house (scripted script) head length).run [] = (verdict, calls) ↔
      Judges hash house script head length verdict calls := by
  refine ⟨fun is => ?_, judges_run⟩
  obtain ⟨verdict', calls', judges⟩ := judges_there (hash := hash) (house := house)
    (script := script) head length
  rw [judges_run judges] at is
  cases is
  exact judges

/-! ## What is let in -/

theorem listed {row : String × List (Option String) × Route} (inside : row ∈ routes) :
    row.2.2 ∈ [.health, .me, .catalog, .entry, .lookup, .matches, .bundle, .check] ∧
      (row.2.2 = .entry → row.2.1 = [some "v1", some "entries", none]) ∧
      (row.2.2 = .check → row.2.1 = [some "v1", some "check", none]) ∧
      (row.2.2 = .bundle → row.2.1 = [some "v1", some "bundles", none] ∨
        row.2.1 = [some "v1", some "bundles", none, some "pieces", none]) := by
  revert row
  decide

theorem health_row {head : Head} (get : head.method = ascii "GET") :
    Row head (ascii "/v1/health") ("GET", [some "v1", some "health"], .health) [] :=
  ⟨get, [ascii "v1", ascii "health"], .word (.word .done), by decide, by decide⟩

theorem admitted_fine {head : Head} {length : Nat} {request : Admitted} {calls : List Call}
    (judges : Judges hash house script head length (.admitted request) calls) :
    Fine request := by
  cases judges with
  | admitted parts enters finds first room =>
    cases finds with
    | @found before after row captures all fits earlier =>
      have inside : row ∈ routes := by rw [all]; simp
      obtain ⟨own, entry, check, bundle⟩ := listed inside
      refine ⟨own, fun other => ?_, fun is => ?_, fun is => ?_⟩
      · cases enters with
        | founder _ _ => exact ⟨_, rfl⟩
        | health get path =>
          exfalso
          subst path
          cases before with
          | nil =>
            have same := congrArg List.head? all
            cases same
            exact other rfl
          | cons first before =>
            have same := congrArg List.head? all
            cases same
            exact earlier _ (by simp) _ (health_row get)
      · obtain ⟨_, segments, fits, _⟩ := fits
        have pattern : ∃ word, row.2.1 = [some "v1", some word, none] :=
          is.elim (fun is => ⟨_, entry is⟩) fun is => ⟨_, check is⟩
        obtain ⟨_, pattern⟩ := pattern
        rw [pattern] at fits
        cases fits with
        | word fits => cases fits with
          | word fits => cases fits with
            | capture _ fits => cases fits; exact ⟨_, rfl⟩
      · obtain ⟨_, segments, fits, _⟩ := fits
        rcases bundle is with row_ | row_
        · rw [row_] at fits
          cases fits with
          | word fits => cases fits with
            | word fits => cases fits with
              | capture _ fits => cases fits; exact .inl ⟨_, rfl⟩
        · rw [row_] at fits
          cases fits with
          | word fits => cases fits with
            | word fits => cases fits with
              | capture _ fits => cases fits with
                | word fits => cases fits with
                  | capture _ fits => cases fits; exact .inr ⟨_, _, rfl⟩

/-! ## The reply -/

/-- What goes out behind an operation. -/
def madeOf (hash : Fvapi.Store.Hash) (request : Admitted) (cursor : Bool) : Outcome → Told
  | .object bytes => hand hash request bytes
  | outcome => send request.route (conclude request.route cursor outcome)

theorem made_other {request : Admitted} {cursor : Bool} {outcome : Outcome}
    (other : ∀ bytes, outcome ≠ .object bytes) :
    madeOf hash request cursor outcome =
      send request.route (conclude request.route cursor outcome) := by
  cases outcome with
  | object bytes => exact (other bytes rfl).elim
  | told _ _ | nothing | failed _ _ => rfl

theorem concludes_other {route : Route} {cursor : Prop} {outcome : Outcome} {made : Nat × Value}
    (concludes : Concludes route cursor outcome made) : ∀ bytes, outcome ≠ .object bytes := by
  rintro bytes rfl
  cases concludes

theorem run_run (request : Admitted) (body : ByteArray) :
    (Fvapi.Serve.run hash (scripted script) request body).run [] =
      match decideRequest request.route request.query body with
      | .error failure => (send request.route (refusal request.route failure), [])
      | .ok wire => match stepOf hash request wire body script.clock with
        | .tell status value => (send request.route (status, value), [.clock])
        | .ask operation => (madeOf hash request (wire.query.get? "cursor").isSome script.outcome,
            [.clock, .perform operation]) := by
  unfold Fvapi.Serve.run
  cases decideRequest request.route request.query body with
  | error failure => rfl
  | ok wire =>
    dsimp only
    cases step : stepOf hash request wire body script.clock with
    | tell status value =>
      simp [scripted, StateT.run, bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, StateT.pure, step]
    | ask operation =>
      cases outcome : script.outcome <;>
        simp [scripted, StateT.run, bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, pure, StateT.pure, step, outcome, madeOf]

theorem runs_run {request : Admitted} {body : ByteArray} {told : Told} {calls : List Call}
    (fine : Fine request) (runs : Runs hash script request body told calls) :
    (Fvapi.Serve.run hash (scripted script) request body).run [] = (told, calls) := by
  rw [run_run]
  cases runs with
  | refused outcome sends =>
    rw [Wire.request_complete outcome]
    dsimp only
    rw [(send_iff ..).mp sends]
  | told outcome means sends =>
    rw [Wire.request_complete outcome]
    dsimp only
    rw [means_step hash fine means]
    dsimp only
    rw [(send_iff ..).mp sends]
  | asked outcome means concludes sends =>
    rw [Wire.request_complete outcome]
    dsimp only
    rw [means_step hash fine means]
    dsimp only
    rw [made_other (concludes_other concludes),
      (conclude_iff _ _ _ (concludes_other concludes)).mp concludes, (send_iff ..).mp sends]
  | handed outcome means is hands =>
    rw [Wire.request_complete outcome]
    dsimp only
    rw [means_step hash fine means]
    dsimp only
    rw [is, madeOf, (hand_iff ..).mp hands]

theorem runs_there {request : Admitted} (body : ByteArray) (fine : Fine request) :
    ∃ told calls, Runs hash script request body told calls := by
  have outcome := Wire.request_sound request.route request.query body
  cases read : decideRequest request.route request.query body with
  | error failure =>
    rw [read] at outcome
    exact ⟨_, _, .refused outcome ((send_iff ..).mpr rfl)⟩
  | ok wire =>
    rw [read] at outcome
    obtain ⟨step, means⟩ := means_there hash script.clock fine outcome
    cases step with
    | tell status value => exact ⟨_, _, .told outcome means ((send_iff ..).mpr rfl)⟩
    | ask operation =>
      cases is : script.outcome with
      | object bytes => exact ⟨_, _, .handed outcome means is ((hand_iff ..).mpr rfl)⟩
      | told _ _ | nothing | failed _ _ =>
        have other : ∀ bytes, script.outcome ≠ .object bytes := by
          intro bytes same
          rw [same] at is
          cases is
        exact ⟨_, _, .asked outcome means ((conclude_iff _ _ _ other).mpr rfl)
          ((send_iff ..).mpr rfl)⟩

theorem run_iff {request : Admitted} {body : ByteArray} {told : Told} {calls : List Call}
    (fine : Fine request) :
    (Fvapi.Serve.run hash (scripted script) request body).run [] = (told, calls) ↔
      Runs hash script request body told calls := by
  refine ⟨fun is => ?_, runs_run fine⟩
  obtain ⟨told', calls', runs⟩ := runs_there (hash := hash) (script := script) body fine
  rw [runs_run fine runs] at is
  cases is
  exact runs

end FvapiProof.Serve
