import FvapiProof.Http.Machine
import FvapiProof.Serve.Asks

/-! From the bytes of a connection to the calls of the service (domain Serve, claim `Carries`). -/
namespace FvapiProof.Serve

open Fvapi.Http Fvapi.Json Fvapi.Serve
open FvapiSpec.Http (Story Begins)
open FvapiSpec.Serve

/-! ## What a story says of the request in hand -/

/-- More bytes change nothing about what the service is wanted for. -/
theorem story_grows {input told : Bytes} {answers : List Answer} {want : Want}
    (story : Story input answers told want) (tail : Bytes)
    (asked : (∃ head length, want = .judge head length) ∨ ∃ head body, want = .run head body) :
    Story (input ++ tail) answers told want := by
  induction story with
  | waits | large | broken | refused | lets | ends => simp at asked
  | asks begins => exact .asks (Http.begins_more begins tail)
  | passes begins goes _ ih => exact .passes (Http.begins_more begins tail) goes (ih asked)
  | runs begins long body =>
    refine .runs (Http.begins_more begins tail) (by rw [List.length_append]; omega) ?_
    rw [List.take_append_of_le_length long]
    exact body
  | goesOn begins long goes _ ih =>
    refine .goesOn (Http.begins_more begins tail) (by rw [List.length_append]; omega) goes ?_
    rw [List.drop_append_of_le_length long]
    exact ih asked

/-- A head that is judged stands in the bytes that came. -/
theorem story_judges {input told : Bytes} {answers : List Answer} {head : Head} {length : Nat}
    (story : Story input answers told (.judge head length)) :
    ∃ pending frame rest, Begins pending head frame rest ∧ frame.length = length := by
  generalize same : Want.judge head length = want at story
  induction story with
  | waits | large | broken | refused | lets | runs | ends => cases same
  | asks begins => cases same; exact ⟨_, _, _, begins, rfl⟩
  | passes _ _ _ ih => exact ih same
  | goesOn _ _ _ _ ih => exact ih same

/-- A request that is run was let in. -/
theorem story_runs {input told : Bytes} {answers : List Answer} {head : Head} {body : ByteArray}
    (story : Story input answers told (.run head body)) :
    ∃ before said, answers = before ++ [.take] ∧
      Story input before said (.judge head body.size) := by
  generalize same : Want.run head body = want at story
  induction story with
  | waits | large | broken | asks | refused | lets | ends => cases same
  | runs begins long is =>
    cases same
    have := Http.bytes_length body
    rw [is, List.length_take, Nat.min_eq_left long] at this
    exact ⟨[], [], rfl, this ▸ .asks begins⟩
  | passes begins goes _ ih =>
    obtain ⟨before, said, rfl, story⟩ := ih same
    exact ⟨_ :: before, _, rfl, .passes begins goes story⟩
  | goesOn begins long goes _ ih =>
    obtain ⟨before, said, rfl, story⟩ := ih same
    exact ⟨_ :: _ :: before, _, rfl, .goesOn begins long goes story⟩

theorem target_short {head : Head} {input told : Bytes} {answers : List Answer} {length : Nat}
    (story : Story input answers told (.judge head length)) : head.target.length ≤ headLimit := by
  obtain ⟨_, _, _, ⟨text, _, short, spells, _⟩, _⟩ := story_judges story
  cases spells
  simp only [List.length_append] at short
  omega

/-! ## The answers of the service -/

section

variable {hash : Fvapi.Store.Hash} {house : String × String}

theorem serves_grows {input : Bytes} {moments : List Moment} {answers : List Answer}
    {calls : List Call} {waiting : Option Admitted}
    (serves : Serves hash house input moments answers calls waiting) (tail : Bytes) :
    Serves hash house (input ++ tail) moments answers calls waiting := by
  induction serves with
  | start => exact .start
  | refuses _ story judges ih =>
    exact .refuses ih (story_grows story tail (.inl ⟨_, _, rfl⟩)) judges
  | letsIn _ story judges ih =>
    exact .letsIn ih (story_grows story tail (.inl ⟨_, _, rfl⟩)) judges
  | replies _ story runs ih =>
    exact .replies ih (story_grows story tail (.inr ⟨_, _, rfl⟩)) runs

/-- Whom the last answer let in, on which head. -/
theorem serves_let {input : Bytes} {moments : List Moment} {before : List Answer}
    {calls : List Call} {waiting : Option Admitted}
    (serves : Serves hash house input moments (before ++ [.take]) calls waiting) :
    ∃ request said head length moment more, waiting = some request ∧
      Story input before said (.judge head length) ∧
      Judges hash house (Moment.toScript moment) head length (.admitted request) more := by
  generalize same : before ++ [Answer.take] = answers at serves
  cases serves with
  | start => simp at same
  | refuses | replies =>
    have := (List.append_inj' same rfl).2
    simp [Moment.reply] at this
  | letsIn _ story judges =>
    obtain rfl := (List.append_inj' same rfl).1
    exact ⟨_, _, _, _, _, _, rfl, story, judges⟩

theorem admitted_short {script : Script} {head : Head} {length : Nat} {request : Admitted}
    {calls : List Call} (judges : Judges hash house script head length (.admitted request) calls) :
    length ≤ 1048576 := by
  cases judges with
  | admitted _ _ _ first _ =>
    cases first with
    | fine _ less => split at less <;> omega

/-- The verdict that let in the request of a body. -/
theorem serves_run {input told : Bytes} {moments : List Moment} {answers : List Answer}
    {calls : List Call} {waiting : Option Admitted} {head : Head} {body : ByteArray}
    (serves : Serves hash house input moments answers calls waiting)
    (story : Story input answers told (.run head body)) :
    ∃ request moment more, waiting = some request ∧ head.target.length ≤ headLimit ∧
      Judges hash house (Moment.toScript moment) head body.size (.admitted request) more := by
  obtain ⟨before, said, rfl, asked⟩ := story_runs story
  obtain ⟨request, _, _, _, moment, more, is, asked', judges⟩ := serves_let serves
  obtain ⟨_, same⟩ := Http.story_one asked asked'
  cases same
  exact ⟨request, moment, more, is, target_short asked, judges⟩

/-- Behind each operation is a request that was let in, + what it means. -/
theorem serves_asked {input : Bytes} {moments : List Moment} {answers : List Answer}
    {calls : List Call} {waiting : Option Admitted}
    (serves : Serves hash house input moments answers calls waiting) {operation : Operation}
    (inside : .perform operation ∈ calls) :
    ∃ moment ∈ moments, ∃ (script : Script) (head : Head) (body : ByteArray)
      (request : Admitted) (more : List Call) (wire : Fvapi.Wire.Request),
      head.target.length ≤ headLimit ∧
      Judges hash house script head body.size (.admitted request) more ∧
      FvapiSpec.Wire.RequestOutcome request.route request.query body (.ok wire) ∧
      Means hash request body wire moment.clock (.ask operation) := by
  have none_ {script : Script} {head : Head} {length : Nat} {verdict : Verdict}
      {more : List Call} (judges : Judges hash house script head length verdict more) :
      .perform operation ∉ more := by
    have entered {path : Bytes} {founder : Option Founder} {calls : List Call}
        (enters : Enters hash house script head path founder calls) :
        .perform operation ∉ calls := by cases enters <;> simp
    cases judges with
    | nobody => simp
    | nowhere _ enters | early _ enters => exact entered enters
    | full _ enters | admitted _ enters => simpa using entered enters
  induction serves with
  | start => cases inside
  | refuses _ _ judges ih | letsIn _ _ judges ih =>
    obtain ⟨moment, there, rest⟩ := ih ((List.mem_append.mp inside).resolve_right (none_ judges))
    exact ⟨moment, List.mem_append_left _ there, rest⟩
  | @replies _ _ _ _ _ head body moment request _ before story runs ih =>
    rcases List.mem_append.mp inside with early | now
    · exact ih early
    · obtain ⟨_, _, _, is, short, judges⟩ := serves_run before story
      cases is
      cases runs with
      | refused => cases now
      | told => simp at now
      | asked outcome means _ _ | handed outcome means _ _ =>
        simp only [List.mem_cons, Call.perform.injEq, List.not_mem_nil, or_false, reduceCtorEq,
          false_or] at now
        subst now
        exact ⟨moment, by simp, _, head, body, _, _, _, short, judges, outcome, means⟩

/-! ## The program -/

/-- The program as the claim speaks of it. -/
abbrev program (hash : Fvapi.Store.Hash) (house : String × String) :
    Server (Turn × Option (Hand Case)) :=
  ⟨(Fvapi.Http.start, none), fun state => state.1.say, fun state => state.1.want,
    fun state piece => (state.1.received piece, state.2),
    fun world stopping state =>
      (Fvapi.Serve.plain hash house world (pure stopping)).answer state.1 state.2⟩

/-- What stands behind a verdict. -/
def behind (turn : Turn) (stopping : Bool) : Verdict → Turn × Option (Hand Case)
  | .admitted request => (turn.answered .take, some ⟨{ request := some request }, false⟩)
  | .refused told => (turn.answered (.reply { told.reply with
      last := told.reply.last || stopping }), some ⟨{ told := some told }, true⟩)

theorem answer_judge {world : World (StateM (List Call))} {stopping : Bool} {turn : Turn}
    {hand : Option (Hand Case)} {head : Head} {length : Nat} {verdict : Verdict}
    {more : List Call} (want : turn.want = .judge head length)
    (judged : (judge hash house world head length).run [] = (verdict, more)) :
    ((Fvapi.Serve.plain hash house world (pure stopping)).answer turn hand).run [] =
      (behind turn stopping verdict, more) := by
  have judged : judge hash house world head length [] = (verdict, more) := judged
  unfold Service.answer
  simp only [want, Fvapi.Serve.plain, StateT.run, bind, StateT.bind, judged]
  cases verdict <;> rfl

theorem answer_run {world : World (StateM (List Call))} {stopping : Bool} {turn : Turn}
    {request : Admitted} {head : Head} {body : ByteArray} {told : Told} {more : List Call}
    (want : turn.want = .run head body)
    (ran : (Fvapi.Serve.run hash world request body).run [] = (told, more)) :
    ((Fvapi.Serve.plain hash house world (pure stopping)).answer turn
        (some ⟨{ request := some request }, false⟩)).run [] =
      ((turn.answered (.reply { told.reply with last := told.reply.last || stopping }),
        some ⟨{ request := some request, told := some told }, true⟩), more) := by
  have ran : Fvapi.Serve.run hash world request body [] = (told, more) := ran
  unfold Service.answer
  simp only [want, Fvapi.Serve.plain, StateT.run, bind, StateT.bind, ran]
  rfl

/-- The one who was let in + has no reply yet stands in the hand. -/
theorem carried {input told : Bytes} {moments : List Moment} {asked : Nat} {calls : List Call}
    {state : Turn × Option (Hand Case)}
    (lives : Lives (program hash house) input moments asked told calls state) :
    ∃ answers waiting, answers.length = asked ∧
      Serves hash house input moments answers calls waiting ∧
      FvapiSpec.Http.Run Http.machine input answers told state.1 ∧
      ∀ request, waiting = some request → state.2 = some ⟨{ request := some request }, false⟩ := by
  induction lives with
  | start => exact ⟨_, _, rfl, .start, .start, fun _ no => by cases no⟩
  | received _ want some_ most ih =>
    obtain ⟨answers, waiting, each, serves, run, hand⟩ := ih
    exact ⟨answers, waiting, each, serves_grows serves _, .received run want some_ most, hand⟩
  | @judged _ _ _ _ _ _ state next head length moment _ want is ih =>
    obtain ⟨answers, waiting, each, serves, run, _⟩ := ih
    have story := (Http.follows run).1
    rw [show state.1.want = .judge head length from want] at story
    cases judged : (judge hash house (scripted moment.toScript) head length).run [] with
    | mk verdict calls' =>
      have made := answer_judge (hash := hash) (house := house) (stopping := moment.stopping)
        (hand := state.2) want judged
      have both := made.symm.trans is
      have judges := judge_iff.mp judged
      cases verdict with
      | admitted request =>
        cases both
        refine ⟨_, _, by simp [each], .letsIn serves story judges, .answered run ?_,
          fun _ own => ?_⟩
        · rw [show Http.machine.want state.1 = .judge head length from want]
          trivial
        · cases own
          rfl
      | refused told =>
        cases both
        refine ⟨_, _, by simp [each], .refuses serves story judges, .answered run ?_,
          fun _ own => by cases own⟩
        rw [show Http.machine.want state.1 = .judge head length from want]
        trivial
  | @ran _ _ _ _ _ _ state next head body moment _ want is ih =>
    obtain ⟨answers, waiting, each, serves, run, hand⟩ := ih
    have story := (Http.follows run).1
    rw [show state.1.want = .run head body from want] at story
    obtain ⟨request, _, _, rfl, _, judges⟩ := serves_run serves story
    cases ran : (Fvapi.Serve.run hash (scripted moment.toScript) request body).run [] with
    | mk told calls' =>
      have made := answer_run (hash := hash) (house := house) (stopping := moment.stopping) want ran
      rw [show (program hash house).served (scripted moment.toScript) moment.stopping state =
        (Fvapi.Serve.plain hash house (scripted moment.toScript) (pure moment.stopping)).answer
          state.1 state.2 from rfl, hand request rfl] at is
      have both := made.symm.trans is
      cases both
      refine ⟨_, _, by simp [each], .replies serves story
        ((run_iff (admitted_fine judges)).mp ran), .answered run ?_, fun _ own => by cases own⟩
      rw [show Http.machine.want state.1 = .run head body from want]
      trivial

end

end FvapiProof.Serve
