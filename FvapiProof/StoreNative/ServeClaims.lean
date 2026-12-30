import FvapiProof.Store.CrashSteps
import FvapiProof.Store.ServeForm
import FvapiProof.Store.ServeShown
import FvapiProof.Store.ServeWhole

/-! What the store answers (contract `docs/contracts/U4B-native.md` § 4, N3, O1, O7, O9): the claims
of `FvapiSelf.StoreNative`. A run that is over first, whatever it has come to (`Decided`); then the
histories. -/
open private Fvapi.Store.DevRuntime.renderOutcome from Fvapi.Store.DevRuntime

namespace FvapiProof.Store.ServeClaims

open Fvapi.Json (Value)
open Fvapi.Store Fvapi.Store.DevRuntime
open Fvapi.Store.Session (SessionOf)
open FvapiSpec.Store (logicalRefs RelatedLists Representation)
open FvapiSpec.Store.Formats
open FvapiSpec.StoreHistory (Met)
open FvapiSpec.StoreModel (toState toAddress toDigest toLimits)
open FvapiSpec.StoreNative (Call Reply selects)
open FvapiSpec.StoreServe (Tells halted)
open FvapiSpec.StoreServe (waits Made admitted)
open FvapiProof.Store.CrashDrains FvapiProof.Store.CrashHistory
open FvapiProof.Store.CrashRest (Configured Seated Trim Parted)
open FvapiProof.Store.CrashSettle (closed_drain front_fits unavailable)
open FvapiProof.Store.G4Step (DataGrows dataGrows_refl dataGrows_trans)
open FvapiProof.Store.ServeLoop (told)
open FvapiProof.Store.ServeMade (address_kept cast_grows cast_made cast_settles committed none_more
  still)
open FvapiProof.Store.ServeShown (Behind error_told settles_inside)

section Over

/-- What is claimed of a run that is over (`FvapiSelf.StoreNative.Decides`). -/
def Decided (hash : Hash) (limits : Limits) (session after : SessionOf Held)
    (heard : List (Call × Reply)) (answers : List (String × Value))
    (record : FvapiSpec.Store.Acknowledgments) : Prop :=
  let count := answers.length
  let taken := (waits session).take count
  answers.map (·.1) = taken.map (·.1) ∧ (waits session ≠ [] → answers ≠ []) ∧
  waits after = (waits session).drop count ∧ after.carried = session.carried.drop count ∧
  if session.state.poisoned then after.state.poisoned = true ∧
    ∀ answer ∈ answers, answer.2 = FvapiSpec.Store.jsonObject
      [("error", FvapiSpec.Store.jsonObject [("tag", .str "unavailable")])]
  else count ≤ (admitted session).length ∧
  ∃ address state outcomes,
    Made hash session heard (taken.map (·.2)) address state outcomes ∧
    if after.state.poisoned then
      answers.map (·.2) = outcomes.map (halted
        (if heard.any fun call => selects call.1 then "indeterminate" else "known_not_committed")) ∧
      record.inFlight = (if heard.any fun call => selects call.1 then some state else none)
    else ∃ stands, after.state.root = some stands ∧ toState stands.state = state ∧
      ((session.state.root.map fun root => toState root.state) = some state →
        after.state.root = session.state.root) ∧
      ((session.state.root.map fun root => toState root.state) ≠ some state →
        Representation (Convert.hash hash) (toLimits limits) state
          (toAddress stands.data.address) (Convert.world stands.data.world)
          ⟨toDigest stands.reference.digest, stands.reference.bytes⟩) ∧
      (∀ logical ∈ logicalRefs state,
        address logical = toAddress stands.data.address logical) ∧
      RelatedLists (Tells (toAddress stands.data.address) (Convert.world stands.data.world))
        outcomes (answers.map (·.2))

variable {hash : Hash} {settings : Engine.Settings} {session next : SessionOf Held}
  {sealed : SealedRoot} {answers : List (String × Value)} {heard : List (Call × Reply)}
  {response : Native.Response} {taken : List PendingTicket}
  {record : FvapiSpec.Store.Acknowledgments}

/-! Its commands: the longest-waiting ones. -/

theorem front_waits (front : taken <+: session.state.queue.waiting) :
    (waits session).take taken.length = taken.map fun ticket => (ticket.id, ticket.command) := by
  unfold waits
  rw [← List.map_take, ← List.prefix_iff_eq_take.mp front]

theorem parted_waits {count : Nat} (parted : Parted session next count) :
    waits next = (waits session).drop count := by
  unfold waits
  rw [parted.waiting, List.map_drop]

theorem waits_some (some' : waits session ≠ []) : session.state.queue.waiting ≠ [] := fun none' =>
  some' (by unfold waits; rw [none']; rfl)

/-- Nothing was waiting. -/
theorem nothing_decided (valid : settings.limits.Valid)
    (seated : Seated hash settings session sealed) (trim : Trim session sealed)
    (clean : session.state.poisoned = false)
    (none' : drainPrefix settings.limits session.state.queue = [])
    (rests : Seated hash settings next sealed.resident) (same : next.state.poisoned = false)
    (parted : Parted session next 0) : Decided hash settings.limits session next [] [] record := by
  refine ⟨rfl, fun some' => ?_, parted_waits parted, parted.carried, ?_⟩
  · exact absurd none' (front_fits valid (waits_some some') fun ticket inside =>
      (seated.queue.room ticket inside).2.1)
  rw [ite_eq_right (by rw [clean]; exact Bool.false_ne_true)]
  refine ⟨Nat.zero_le _, toAddress sealed.data.address, toState sealed.state, [],
    ⟨sealed, [], seated.rooted, .nothing, fun _ _ => rfl, fun _ _ => .same .nil rfl⟩, ?_⟩
  rw [ite_eq_right (by rw [same]; exact Bool.false_ne_true)]
  refine ⟨sealed, ?_, rfl, fun _ => ?_, fun other => ?_, fun _ _ => rfl, trivial⟩
  · rw [rests.rooted, trim.slim]
  · rw [rests.rooted, trim.slim, seated.rooted]
  · exact absurd (by rw [seated.rooted]; rfl) other

/-- A run before it has failed: its commands are turned away. -/
theorem closed_decided (seated : Seated hash settings session sealed)
    (closed : session.state.poisoned = true) (parted : Parted session next answers.length)
    (after : next.state.poisoned = true) (some' : session.carried ≠ [] → answers ≠ [])
    (ids : answers.map Prod.fst =
      (session.state.queue.waiting.take answers.length).map PendingTicket.id)
    (tells : ∀ answer ∈ answers, answer.2 = unavailable) :
    Decided hash settings.limits session next heard answers record := by
  refine ⟨?_, fun waiting => some' fun none' => ?_, parted_waits parted, parted.carried, ?_⟩
  · unfold waits
    rw [← List.map_take, List.map_map]
    exact ids
  · have order := seated.queue.order
    rw [none'] at order
    exact waits_some waiting (List.map_eq_nil_iff.mp order)
  rw [ite_eq_left closed]
  exact ⟨after, tells⟩

/-- A run that took these tickets, one at least, + has answered them with these values. -/
theorem taken_decided {values : List Value} (front : taken <+: session.state.queue.waiting)
    (some' : taken ≠ []) (long : taken.length = values.length)
    (clean : session.state.poisoned = false) (few : taken.length ≤ (admitted session).length)
    (parted : Parted session next taken.length)
    (rest : ∃ address state outcomes,
      Made hash session heard (taken.map PendingTicket.command) address state outcomes ∧
        if next.state.poisoned then
          values = outcomes.map (halted (if heard.any fun call => selects call.1 then
            "indeterminate" else "known_not_committed")) ∧
          record.inFlight = (if heard.any fun call => selects call.1 then some state else none)
        else ∃ stands, next.state.root = some stands ∧ toState stands.state = state ∧
          ((session.state.root.map fun root => toState root.state) = some state →
            next.state.root = session.state.root) ∧
          ((session.state.root.map fun root => toState root.state) ≠ some state →
            Representation (Convert.hash hash) (toLimits settings.limits) state
              (toAddress stands.data.address) (Convert.world stands.data.world)
              ⟨toDigest stands.reference.digest, stands.reference.bytes⟩) ∧
          (∀ logical ∈ logicalRefs state,
            address logical = toAddress stands.data.address logical) ∧
          RelatedLists (Tells (toAddress stands.data.address) (Convert.world stands.data.world))
            outcomes values) :
    Decided hash settings.limits session next heard ((taken.map PendingTicket.id).zip values)
      record := by
  have lengths : ((taken.map PendingTicket.id).zip values).length = taken.length := by
    rw [List.length_zip, List.length_map, ← long, Nat.min_self]
  have ids : ((taken.map PendingTicket.id).zip values).map Prod.fst =
      taken.map PendingTicket.id :=
    List.map_fst_zip (by rw [List.length_map, long]; exact Nat.le_refl _)
  have told : ((taken.map PendingTicket.id).zip values).map Prod.snd = values :=
    List.map_snd_zip (by rw [List.length_map, long]; exact Nat.le_refl _)
  unfold Decided
  dsimp only
  rw [lengths, front_waits front, ids, told]
  refine ⟨by rw [List.map_map]; rfl, fun _ none' => ?_, parted_waits parted, parted.carried, ?_⟩
  · have none' := congrArg List.length none'
    rw [lengths] at none'
    exact some' (List.length_eq_zero_iff.mp none')
  rw [ite_eq_right (by rw [clean]; exact Bool.false_ne_true), List.map_map]
  exact ⟨few, rest⟩

theorem lost_halted (heard : List (Call × Reply)) (outcome : Except DecisionError Settled) :
    lost (stopping heard) outcome = halted
      (if heard.any fun call => selects call.1 then "indeterminate" else "known_not_committed")
        (told outcome) := by
  cases outcome with
  | error error =>
    show Value.object [("error", _)] = FvapiSpec.Store.jsonObject [("error", _)]
    rw [error_told]
    rfl
  | ok settled =>
    show Value.object [("error", DevRender.runtimeError (.stopped (stopping heard)))] = _
    unfold stopping
    split <;> rfl

/-- A run of the engine that is over. -/
theorem drains_decided {v : View} {met : Met} {h : Hand} {goal : Option SealedRoot}
    {before : FvapiSpec.Store.Acknowledgments}
    (drains : Drains hash v settings met session h taken goal before heard response)
    (over : response.state.pending = none)
    (published : SessionOf.publish { session with state := response.state } =
      .ok (next, answers)) (valid' : settings.limits.Valid) :
    Decided hash settings.limits session next heard answers
      (FvapiSpec.StoreHistory.told next answers v.record) := by
  have ready := drains.ready
  have is := drains.state
  have clean : session.state.poisoned = false := is ▸ ready.clean
  have rooted : session.state.root = some h.root := is ▸ ready.rooted
  have front : taken <+: session.state.queue.waiting := is ▸ drains.front
  have few : taken.length ≤ (admitted session).length := by
    unfold admitted
    rw [← is, ready.configured, ready.rooted]
    exact drains.within.length_le
  cases drains.draining with
  | draws _ pending => rw [over] at pending; cases pending
  | makes _ pending => rw [over] at pending; cases pending
  | asks _ pending => rw [over] at pending; cases pending
  | swaps _ pending => rw [over] at pending; cases pending
  | @done m root data prepared outcomes queue calm steady settles grows which cast renders rested
      leaves =>
    obtain ⟨valid, more, bound⟩ := cast_grows ready cast
    have inside : ∀ own, .ok own ∈ prepared.outcomes.map told →
        ∀ logical ∈ ServeShown.resultRefs own.counters own.result,
          logical ∈ logicalRefs (toState prepared.state) := by
      obtain ⟨_, -, settled⟩ := cast_settles ready cast
      exact settles_inside (settled [] none_more)
    rcases which with ⟨rfl, -, same⟩ | ⟨made, rfl, -, -⟩
    · obtain ⟨next', published', rests, -, after, -, parted⟩ := drained_seated is ready
        drains.seated ready.installed ready.backed rfl (dataGrows_trans ready.staged grows) grows
          settles leaves
      cases published.symm.trans published'
      rw [drains.trim.slim] at rests
      have state := still ready cast same.operation
      have its := dataGrows_trans ready.staged more
      refine taken_decided front drains.some' (settle_long settles) clean few parted
        ⟨_, _, _, cast_made ready is cast, ?_⟩
      rw [ite_eq_right (by rw [after]; exact Bool.false_ne_true)]
      refine ⟨h.root, rests.rooted, state.symm, fun _ => rests.rooted.trans rooted.symm,
        fun other => absurd (by rw [rooted, state]; rfl) other, fun logical held => ?_,
        Behind.outcomes ⟨ready.installed, state.symm, bound, dataGrows_refl _, its⟩ inside renders⟩
      exact address_kept (committed ready.installed).1.1 ready.installed.roots its logical
        (state ▸ held)
    · obtain ⟨next', published', rests, -, after, -, parted⟩ := drained_seated is ready
        drains.seated made.installed made.backed made.founder (dataGrows_refl _) grows settles
          leaves
      cases published.symm.trans published'
      refine taken_decided front drains.some' (settle_long settles) clean few parted
        ⟨_, _, _, cast_made ready is cast, ?_⟩
      rw [ite_eq_right (by rw [after]; exact Bool.false_ne_true)]
      have state : toState root.resident.state = toState prepared.state :=
        congrArg toState made.state
      refine ⟨root.resident, rests.rooted, state, fun same => ?_, fun _ => ?_, fun logical held =>
        (address_kept valid bound made.kept logical held).symm, Behind.outcomes
          ⟨rests.installed, state, bound, made.kept,
            SessionResident.resident_fewer made.installed.live, fun _ _ found => found⟩
              inside renders⟩
      · rw [rooted] at same
        have same := congrArg (fun state => state.counters.operation)
          ((Option.some.inj same).trans state.symm)
        exact absurd same made.other
      · have limits : h.config.limits = settings.limits := by
          obtain ⟨config, configIs, configured⟩ := drains.seated.configured
          rw [← is, ready.configured] at configIs
          exact Option.some.inj configIs ▸ configured.limits
        have means := rests.installed.represents (limits := toLimits settings.limits) valid'
          fun kind => limits ▸ made.fits kind
        rw [← SnapshotCollections.to_address_model, state] at means
        exact means
  | stops aims _ _ settles grows cast _ _ leaves =>
    obtain ⟨next', published', rests, -, closed, -, parted⟩ := drained_seated is ready drains.seated
      ready.installed ready.backed rfl (dataGrows_trans ready.staged grows) grows settles leaves
    cases published.symm.trans published'
    refine taken_decided front drains.some' (settle_long settles) clean few parted
      ⟨_, _, _, cast_made ready is cast, ?_⟩
    rw [ite_eq_left closed, List.map_map]
    refine ⟨List.map_congr_left fun outcome _ => lost_halted heard outcome, ?_⟩
    rw [told_stopped closed rests.rooted fun answer inside => by
      obtain ⟨error, is, _⟩ := lost_halts (heard := heard) _ _ (List.of_mem_zip inside).2
      rw [is]
      rfl]
    show v.record.inFlight = _
    cases drains.noted with
    | as none' is =>
      rw [none', is]
      exact drains.idle
    | begun some' goalIs is =>
      rw [some', is]
      exact goalIs.symm.trans (aims some')
    | durable some' goalIs is =>
      rw [some', is]
      exact goalIs.symm.trans (aims some')

end Over

section Histories

open FvapiSpec.StoreHistory (Process Run Ended)

variable {hash : Hash} {root : Fvapi.Sys.Files.RootPath} {w : FvapiSpec.StoreHistory.World}
  {p after : Process} {run : Run} {ended : Ended} {response : Native.Response}

theorem longer (w : FvapiSpec.StoreHistory.World) (ended : Ended) :
    w.past ≠ ended :: w.past := fun same => by
  have same := congrArg List.length same
  rw [List.length_cons] at same
  omega

/-- A drain that has come to its end: its answers = what the session has published. -/
theorem goes_ended (past : (w.goes p run response).past = ended :: w.past)
    (still : (w.goes p run response).process = some after) (drained : ended.operation = .drains) :
    run.operation = .drains ∧ response.state.pending = none ∧ ∃ answers,
      SessionOf.publish { p.session with state := response.state } = .ok (after.session, answers) ∧
        (w.goes p run response).record =
          FvapiSpec.StoreHistory.told after.session answers w.record ∧
        ended = ⟨.drains, run.heard, after.session.state.poisoned, answers⟩ := by
  obtain ⟨operation, state, heard⟩ := run
  cases pending : response.state.pending with
  | some _ =>
    rw [goes_waits (by rw [pending]; rfl)] at past
    exact absurd past (longer w ended)
  | none =>
  have adopted : operation ≠ .drains → operation ≠ .closes → False := fun other open' => by
    unfold FvapiSpec.StoreHistory.World.goes at past
    cases operation with
    | drains => exact other rfl
    | closes => exact open' rfl
    | _ =>
      simp only [pending, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at past
      split at past
      · obtain ⟨rfl, -⟩ := List.cons.inj past
        cases drained
      · split at past
        · exact longer w ended past
        · obtain ⟨rfl, -⟩ := List.cons.inj past
          cases drained
  cases operation with
  | drains =>
    cases published : SessionOf.publish { p.session with state := response.state } with
    | error trap =>
      unfold FvapiSpec.StoreHistory.World.goes at past
      simp only [pending, published, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at past
      exact absurd past (longer w ended)
    | ok told =>
      obtain ⟨session, answers⟩ := told
      rw [goes_drains pending published] at past still
      cases still
      exact ⟨rfl, rfl, answers, rfl, by rw [goes_drains pending published],
        (List.cons.inj past).1.symm⟩
  | closes =>
    rw [goes_closes pending] at still
    cases still
  | creates => exact (adopted (fun is => by cases is) (fun is => by cases is)).elim
  | opens => exact (adopted (fun is => by cases is) (fun is => by cases is)).elim

theorem decides : FvapiSelf.StoreNative.Decides := by
  intro hash root w next p after ended shape component reached step is still past drained
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  have valid : p.settings.limits.Valid := by
    have hand := holds.hand
    rw [is] at hand
    exact hand.1.valid
  show Decided hash p.settings.limits p.session after.session ended.heard ended.answers next.record
  cases step with
  | starts free => rw [free] at is; cases is
  | submits => exact absurd past (longer w ended)
  | ticks => exact absurd past (longer w ended)
  | dies => exact absurd past (longer w ended)
  | diesInside => exact absurd past (longer w ended)
  | powerLoss => exact absurd past (longer w ended)
  | @closes p' response is' =>
    obtain ⟨wrong, -⟩ := goes_ended (p := p') (run := ⟨.closes, response.state, []⟩)
      (response := response) past still drained
    cases wrong
  | @drains p' response is' rest ran =>
    cases is.symm.trans is'
    obtain ⟨-, over, answers, published, record, rfl⟩ := goes_ended (p := p)
      (run := ⟨.drains, response.state, []⟩) (response := response) past still drained
    unfold FvapiSpec.StoreHistory.World.begins
    rw [record]
    have hand := holds.hand
    rw [is] at hand
    obtain ⟨owns, hand⟩ := hand
    rw [rest] at hand
    cases hand with
    | clean clean inHand desk medium idle follows =>
      obtain ⟨config, configIs, configured⟩ := inHand.seated.configured
      have ready := ready_rest clean inHand desk medium configIs configured
      rcases draining_first shape ready holds.sure.solid.alive ran with
        ⟨none', nothing⟩ | ⟨taken, goal, some', front, draining⟩
      · subst nothing
        obtain ⟨next', published', rests, -, same, -, parted⟩ :=
          nothing_seated (session := p.session) rfl ready inHand.seated
        cases published.symm.trans published'
        exact nothing_decided owns.valid inHand.seated inHand.trim clean (configured.limits ▸ none')
          rests same parted
      · exact drains_decided (v := view w) (met := p.met) (before := w.record) ⟨rfl, rfl,
          inHand.called, inHand.found, ready, inHand.seated, inHand.trim, holds.sure.solid.alive,
          some', front, inHand.known, inHand.last, idle, follows, .as rfl rfl, draining⟩ over
            published valid
    | closed closed inHand =>
      obtain ⟨response', next', answers', ran', -, published', -, -, parted, after', -, some', ids,
        tells⟩ := closed_drain inHand.seated owns.valid closed
      cases Except.ok.inj (ran.symm.trans ran')
      cases published.symm.trans published'
      exact closed_decided inHand.seated closed parted after' some' ids tells
  | @hears _ run stopped waiting reply kernel response is' runs waits inside ran =>
    cases is.symm.trans is'
    obtain ⟨operation, over, answers, published, record, rfl⟩ :=
      goes_ended (w := w.called run (FvapiRef.Store.NativeCalls.callOf waiting.request) kernel) past
        still drained
    rw [record]
    obtain ⟨-, -, phase⟩ := called_holds shape holds is runs waits inside
    have phase := phase _ ran
    dsimp only at operation
    rw [operation] at phase
    cases phase with
    | drains drains => exact drains_decided drains over published valid

/-- The root that a run is to install is the one that the reviewed run comes to. -/
theorem drains_aims {settings : Engine.Settings} {session : SessionOf Held}
    {heard : List (Call × Reply)} {taken : List PendingTicket} {v : View} {met : Met} {h : Hand}
    {goal : Option SealedRoot} {before : FvapiSpec.Store.Acknowledgments}
    {m : ModelIO.MachineOf Held} {ev : Evaluated} {target : SealedRoot} {prepared : DemandBatch}
    {values : List Value}
    {queue : QueueState} {state : Native.State}
    (drains : Drains hash v settings met session h taken goal before heard response)
    (made : New hash h target prepared)
    (tells : Told hash h taken target target.data prepared ev values queue)
    (cast : Cast hash h taken heard prepared)
    (pending : CrashRuns.Waits h.state (evaluated h taken ev) m state) :
    ∃ target count address outcomes, Run.target ⟨.drains, state, heard⟩ = some target ∧
      Made hash session heard (((waits session).take count).map (·.2)) address
        (toState target.state) outcomes ∧
      ∀ logical ∈ logicalRefs (toState target.state),
        address logical = toAddress target.data.address logical := by
  obtain ⟨valid, -, bound⟩ := cast_grows drains.ready cast
  refine ⟨target, taken.length, toAddress prepared.data.address, prepared.outcomes.map told,
    batch_target tells pending, ?_, fun logical inside => ?_⟩
  · rw [front_waits (drains.state ▸ drains.front), List.map_map, made.state]
    exact cast_made drains.ready drains.state cast
  · rw [made.state] at inside
    exact (address_kept valid bound made.kept logical inside).symm

theorem aims : FvapiSelf.StoreNative.Aims := by
  intro hash root w p run stopped waiting shape component reached is runs drained waits selecting
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  have hand := holds.hand
  rw [is] at hand
  obtain ⟨-, hand⟩ := hand
  rw [runs] at hand
  obtain ⟨operation, state, heard⟩ := run
  obtain ⟨response, same, pending, phase⟩ := hand
  dsimp only at same pending phase drained selecting
  subst same drained
  have waits : @Native.waiting (Held.world hash) response.state = .ok (some (stopped, waiting)) :=
    waits
  have silent : selects (FvapiRef.Store.NativeCalls.callOf waiting.request) = false →
      (heard.any fun call => selects call.1) = false → False := fun here before => by
    rcases selecting with is | is
    · rw [here] at is; cases is
    · rw [before] at is; cases is
  cases phase with
  | drains drains =>
    cases drains.draining with
    | draws _ _ none' _ _ _ _ _ _ _ paused =>
      exact (silent (paused.fine CrashDrains.Drew.before waits).1.calm none').elim
    | makes _ _ none' _ _ _ _ paused =>
      exact (silent (paused.fine CrashTurn.Nears.before waits).1.calm none').elim
    | asks _ _ _ made tells cast asked => exact drains_aims drains made tells cast asked.waits
    | swaps _ _ _ made tells cast paused => exact drains_aims drains made tells cast paused.waits
    | done _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending
    | stops _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending

/-- A process at rest has a standing store in hand. -/
theorem resting {parent : Nat} (holds : Holds hash root parent w) (is : w.process = some p)
    (rest : p.run = none) : Owns p.settings root ∧ ∃ sealed,
      Seated hash p.settings p.session sealed ∧ Trim p.session sealed := by
  have hand := holds.hand
  rw [is] at hand
  obtain ⟨owns, hand⟩ := hand
  rw [rest] at hand
  cases hand with
  | clean _ inHand => exact ⟨owns, _, inHand.seated, inHand.trim⟩
  | closed _ inHand => exact ⟨owns, _, inHand.seated, inHand.trim⟩

theorem stands : FvapiSelf.StoreNative.Stands := by
  intro hash root limits w p sealed shape component valid reached is rest rooted
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  obtain ⟨-, own, seated, -⟩ := resting holds is rest
  cases rooted.symm.trans seated.rooted
  have installed := seated.installed
  obtain ⟨kind, -⟩ := installed.recorded.selected
  have valid : (FvapiSpec.StoreModel.toLimits limits).Valid := valid
  refine ⟨?_, kind, installed.control⟩
  have means := installed.represents_ceilings valid
  rw [← SnapshotCollections.to_address_model] at means
  exact means

theorem queues : FvapiSelf.StoreNative.Queues := by
  intro hash root w p shape component reached is rest
  obtain ⟨parent, holds⟩ := reachable_holds shape component reached
  obtain ⟨-, sealed, seated, trim⟩ := resting holds is rest
  refine ⟨?_, fun key bytes => ⟨fun there => ?_, fun there => ?_⟩,
    fun sources command session ran => ?_, fun wall monotonic session ran => ?_⟩
  · unfold waits
    rw [List.map_map]
    exact seated.queue.order.symm
  · exact (trim.only key bytes there).imp_right fun there => ⟨sealed, seated.rooted, there⟩
  · rcases there with ⟨carried, inside, among⟩ | ⟨own, rooted, there⟩
    · exact seated.held carried inside _ among
    · cases rooted.symm.trans seated.rooted
      exact seated.staged.1 key bytes there
  · obtain ⟨more, clean, clean', -, joins⟩ := CrashRest.submit_seated seated ran
    obtain ⟨ticket, objects, waiting, rfl, carried, came, brought, -⟩ := joins.more
    refine ⟨?_, ticket.id, objects, ?_, fun inside => ?_, carried, came, fun object inside => ?_,
      ?_, ?_, ?_, ?_⟩
    · have form := joins.form
      rw [ServeRead.schema_same]
      cases schema : DevCommand.schema (textAt ticket.command "type") with
      | none => rw [schema] at form; cases form
      | some schema => rw [schema] at form; exact ⟨_, rfl, (ServeForm.shaped _ _).mp form⟩
    · unfold waits
      rw [waiting, List.map_append]
      rfl
    · have once := more.queue.once
      rw [waiting, List.map_append] at once
      unfold waits at inside
      rw [List.map_map] at inside
      exact (List.nodup_append.mp once).2.2 _ inside _ (List.mem_singleton.mpr rfl) rfl
    · rcases brought object inside with ⟨source, among, is⟩ | ⟨bytes, owes, is⟩
      · exact .inl ⟨source, among, is⟩
      · refine .inr ⟨by rw [is], ?_⟩
        rw [ServeForm.audit_owed, owes, is]
        rfl
    · obtain ⟨root, rooted, leans⟩ := joins.whole
      cases rooted.symm.trans seated.rooted
      exact ServeWhole.whole_secures seated.installed.live rooted (leans _ carried)
    · rw [more.rooted, seated.rooted]
    · unfold FvapiSpec.StoreServe.timeOf
      rw [joins.config]
    · rw [clean, clean']
  · obtain ⟨-, config, reads, rfl⟩ := CrashRest.tick_seated seated ran
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Histories

end FvapiProof.Store.ServeClaims
