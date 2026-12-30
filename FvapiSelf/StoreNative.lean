import FvapiSpec.StoreServe
import FvapiSpec.StoreReads

/-! What the store promises (contract `docs/contracts/U4B-native.md` § 4: N3, N4, O1, O3–O9, R8):
claims over every history of `FvapiSpec.StoreHistory`, from any file system on that is on the disk
for good, for any digest function of the right shape. One domain: their proofs rest on nearly the
same theorems, an audit replays those once. Assumed there, not claimed: the kernel's answers +
effects (`FvapiSpec.StoreNative`), the loop that performs each call + hands its answer back
(`Native.completed`), one process at a time. -/
namespace FvapiSelf.StoreNative

/-! ## What is on the disk (N4, O3–O6, O8) -/
section Disk

open FvapiSpec.StoreHistory FvapiSpec.StoreNative FvapiSpec.Store.Formats
open FvapiSpec.Store (State maxNumber Denotes CrashImage GenesisState HealthyRecovery
  AllowedRecoveredState)
open FvapiSpec.StoreModel (toState)
open Fvapi.Json (Value)
open Fvapi.Store (member)

/-- At every moment, whatever a power loss leaves of the disk, the store's name leads to the store +
that opens with the last acknowledged state or the one that a batch was about to install: once an
init or an open has answered, as long as no process has started behind a failed barrier. It holds
all that callers were ever told, by this process or one before, + all that readers were shown
(`HealthyRecovery`, for the one function that the reviewed opening `Opens` is). Something is always
left. -/
def Recovers : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (w : World), HashShape hash → Component root.name → limits.Valid →
    Reachable hash root w → w.trusted = true →
    (∃ image, CrashImage w.kernel.disk image) ∧
    (w.record.initialized = true → ∀ image, CrashImage w.kernel.disk image →
      image.binding w.kernel.disk.parent root.name = some w.kernel.disk.root) ∧
    ∃ openImage, (∀ image, Opens (Convert.hash hash) (readable limits) w.kernel.disk.root image
        (openImage image)) ∧
      HealthyRecovery (Convert.hash hash) (readable limits) openImage w.record w.kernel.disk

/-- Every process that took a store in hand got the state that the reviewed opening finds on that
file system. An init found its name free + made the empty store it was asked for. An open left the
file system as it was. It got what the record it met allows, as long as no process had started
behind a failed barrier: once an init or an open has answered; before that, where nothing stood
under the name as the history began, the empty store of the last init. -/
def Adopts : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (w : World),
    HashShape hash → Component root.name → Reachable hash root w → ∀ a ∈ w.adoptions,
    let named (image : FvapiSpec.Store.Image) := image.binding w.kernel.disk.parent root.name
    (∃ store, named a.image = some store ∧ ∀ limits : Fvapi.Store.Limits, limits.Valid →
      Opens (Convert.hash hash) (readable limits) store a.image (.ok a.state)) ∧
    (∀ wall store founder, a.operation = .creates wall store founder →
      named a.met.image = none ∧ GenesisState store a.state ∧ a.state.founder = founder) ∧
    ((∀ wall store founder, a.operation ≠ .creates wall store founder) →
      a.image = a.met.image ∧ (a.met.trusted = true →
        a.met.record.initialized = true ∨ named w.first = none →
          AllowedRecoveredState a.met.record a.state))

/-- Between two runs the state that readers see is the last acknowledged one, no batch in flight.
The store's files hold the very root that has this state + go on to do so after any power loss, as
long as no process has started behind a failed barrier. After a failure (`poisoned`) the state is
that one or the one the failed batch was to install. -/
def Shows : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (w : World) (p : Process),
    HashShape hash → Component root.name → Reachable hash root w →
    w.process = some p → p.run = none →
    ∃ sealed, p.session.state.root = some sealed ∧
      if p.session.state.poisoned then
        w.record.acknowledged.getLast? = some (toState sealed.state) ∨
          w.record.inFlight = some (toState sealed.state)
      else w.record.acknowledged.getLast? = some (toState sealed.state) ∧
        w.record.inFlight = none ∧ OnDisk w.kernel.disk.live w.kernel.disk.root sealed ∧
        (w.trusted = true → ∀ image, CrashImage w.kernel.disk image →
          OnDisk image w.kernel.disk.root sealed)

/-- Behind a failure nothing goes on. A run that met a `fatal` answer fails (that one more signal
than 64 in a row ends it too = tested); one that fails does no more than close descriptors after the
answer that ended it. A batch's then tells errors alone: a
command's own or `stopped`, with the status `indeterminate` if CURRENT was to be replaced, else
`known_not_committed`. From then on (`poisoned`) the store refuses every submission + settles what
it had taken on, some of it with every drain, without a call to the kernel. -/
def Stops : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (w : World),
    HashShape hash → Component root.name → Reachable hash root w →
    (∀ run ∈ w.past, (∃ call ∈ run.heard, fatal call.1 call.2 = true) → run.failed = true) ∧
    (∀ run ∈ w.past, run.failed = true →
      (∃ closes earlier, run.heard = closes ++ earlier ∧
        (∀ call ∈ closes, ∃ file, call.1 = .close file) ∧
          ∀ call ∈ earlier.head?, served call.2 = false) ∧
      ∀ answer ∈ run.answers, ∃ error, member answer.2 "error" = some error ∧
        (member error "tag" = some (.str "stopped") → member error "status" =
          some (.str (if run.heard.any fun call => selects call.1 then "indeterminate"
            else "known_not_committed")))) ∧
    ∀ p, w.process = some p → p.run = none → p.session.state.poisoned = true →
      (∀ sources command, p.submits hash sources command = .ok (.error
        (.object [("tag", .str "busy"), ("resource", .str "poisoned")]))) ∧
      ∃ response session answers, p.does hash .drains = .ok response ∧
        response.state.pending = none ∧
        ({ p.session with state := response.state }).publish = .ok (session, answers) ∧
        session.state.poisoned = true ∧
        (session.state.root.map fun root => toState root.state) =
          (p.session.state.root.map fun root => toState root.state) ∧
        session.carried = p.session.carried.drop answers.length ∧
        (p.session.carried ≠ [] → answers ≠ [])

/-- Over any answers of the kernel: a run waits for a call that the kernel text speaks about
(`Legal`: a descriptor that is open, one component as a name) + that is the store's to issue
(`Proper`, `Mine`), the one that goes by a path by the trusted parent's; an open changes no name +
no byte, a close does nothing but close, nor does any run behind a `fatal` answer. Between two runs
the store's lock is held; once no process has the store in hand, it is free + no descriptor is open.
-/
def Handles : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (w : World),
    HashShape hash → Component root.name → Reachable hash root w →
    (w.process = none → w.kernel.held = [] ∧ w.kernel.locked = none) ∧
    ∀ p, w.process = some p → (p.run = none → Guarded w.kernel) ∧
      ∀ run, p.run = some run →
        ∃ stopped waiting, run.waits hash = .ok (some (stopped, waiting)) ∧
          let call := FvapiRef.Store.NativeCalls.callOf waiting.request
          Legal w.kernel call ∧ Proper root.name w.kernel call ∧
          Mine p.met.image w.kernel call ∧
          (∀ path, waiting.request = .openParent path → path = root.parent) ∧
          ((∃ call ∈ run.heard, fatal call.1 call.2 = true) → ∃ file, call = .close file) ∧
          (∀ wall, run.operation = .opens wall → changes call = false) ∧
          (run.operation = .closes → ∃ file, call = .close file)

/-- Whatever the kernel answers, what a call does to the disk is a chain of the reviewed persistence
steps, but for the inode that counts as the store's root (`Did`): `Recovers` + `Shows` speak of
every power loss that these steps allow. -/
def Effects : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (w : World),
    HashShape hash → Component root.name → Reachable hash root w →
    ∀ call reply, ∀ next ∈ after w.kernel call reply, Did w.kernel.disk next.disk

/-! On a machine whose storage works. -/

/-- An init on a place without a store ends with one: the empty one it was asked for. -/
def Creates : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (settings : Fvapi.Store.Engine.Settings) (wall : Nat)
      (store founder : String) (w : World), HashShape hash → Component settings.root.name →
    settings.limits.Valid → settings.limits.batchCommands ≤ 1024 → wall ≤ maxNumber →
    Denotes (.scalar .id128) (.str store) → Denotes (.scalar .token) (.str founder) →
    Reachable hash settings.root w → w.process = none →
    w.kernel.disk.live.binding w.kernel.disk.parent settings.root.name = none →
    Takes hash w settings (.creates wall store founder) fun state =>
      state = { store, generation := 0, counters := {}, founder }

/-- A store under its name that the reviewed opening accepts opens with that very state. -/
def Accepts : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (settings : Fvapi.Store.Engine.Settings) (wall : Nat) (w : World)
      (state : State), HashShape hash → Component settings.root.name →
    settings.limits.Valid → settings.limits.batchCommands ≤ 1024 → wall ≤ maxNumber →
    Reachable hash settings.root w → w.process = none →
    ∀ store, w.kernel.disk.live.binding w.kernel.disk.parent settings.root.name = some store →
    Opens (Convert.hash hash) (readable settings.limits) store w.kernel.disk.live (.ok state) →
    Takes hash w settings (.opens wall) (· = state)

/-- A store that ever answered an init or an open opens again, whatever has happened to it since,
with a state that holds all that was told; unless a process has started behind a failed barrier. -/
def Reopens : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (settings : Fvapi.Store.Engine.Settings) (wall : Nat) (w : World),
    HashShape hash → Component settings.root.name →
    settings.limits.Valid → settings.limits.batchCommands ≤ 1024 → wall ≤ maxNumber →
    Reachable hash settings.root w → w.process = none → w.trusted = true →
    w.record.initialized = true →
    Takes hash w settings (.opens wall) (AllowedRecoveredState w.record)

end Disk

/-! ## What the store answers (N3, O1, O7, O9): what is decided, for whom, in which order. The
answers = what the session's own functions return; that the engine's loop hands them on = tested. -/
section Answers

open FvapiSpec.StoreHistory FvapiSpec.StoreNative FvapiSpec.StoreServe FvapiSpec.Store.Formats
open FvapiSpec.Store (AddressMap ObjectObservations Representation logicalRefs RelatedLists Entropy
  EntropyValid DecisionError CurrentEncoding State jsonObject)
open FvapiSpec.StoreModel (toState toAddress toDigest toBytes toLimits)
open Fvapi.Json (Value)
open Fvapi.Store (Held)
open Fvapi.Store.Session (SessionOf)

/-- Between two runs the records of the root that readers see are the reviewed representation of its
state: every fact has its record, every record means its fact, histories + indexes hold them all.
Its CURRENT names that generation's record + its number. -/
def Stands : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (w : World) (p : Process) (sealed : Fvapi.Store.SealedRoot), HashShape hash →
    Component root.name → limits.Valid → Reachable hash root w → w.process = some p → p.run = none →
    p.session.state.root = some sealed →
    let generation : FvapiSpec.Store.RecordRef .generation :=
      ⟨toDigest sealed.reference.digest, sealed.reference.bytes⟩
    Representation (Convert.hash hash) (readable limits) (toState sealed.state)
      (toAddress sealed.data.address) (Convert.world sealed.data.world) generation ∧
    sealed.reference.kind = .generation ∧
    ∃ value, CurrentEncoding value (toBytes sealed.current) ∧
      FvapiSpec.Store.field value "generation" = FvapiSpec.Store.refValue generation.erase ∧
      FvapiSpec.Store.numberAt value "number" = sealed.state.generation

/-- Between two runs every command that waits has what came with it at hand, beside the store's own
objects; nothing else is there. A submission that is taken on has the form of a command. It waits
behind all others, under a ticket that none of them has, with its sources + the audit that it owes,
if any; for nothing that these refer to does it lean on another one that waits (`Secured`); nothing
else changes. A tick changes the time alone. -/
def Queues : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (w : World) (p : Process),
    HashShape hash → Component root.name → Reachable hash root w → w.process = some p →
    p.run = none →
    p.session.carried.map (·.ticket) = (waits p.session).map (·.1) ∧
    (∀ key bytes, p.session.state.staged.observe key = .bytes bytes ↔
      (∃ carried ∈ p.session.carried, (key, bytes) ∈ carried.objects) ∨
        ∃ sealed, p.session.state.root = some sealed ∧ sealed.data.observe key = .bytes bytes) ∧
    (∀ sources command session, p.submits hash sources command = .ok (.ok session) →
      (∃ schema, commandSchema command = some schema ∧ Shaped schema command) ∧
      ∃ ticket objects, waits session = waits p.session ++ [(ticket, command)] ∧
        ticket ∉ (waits p.session).map (·.1) ∧
        session.carried = p.session.carried ++ [⟨ticket, objects⟩] ∧
        (∀ source ∈ sources, kept hash source ∈ objects) ∧
        (∀ object ∈ objects, (∃ source ∈ sources, object = kept hash source) ∨
          object.1 = ⟨.record, hash object.2⟩ ∧ owedAudit command = some (toBytes object.2)) ∧
        (∀ reference, Names command objects reference →
          Secured hash p.session command objects reference) ∧
        session.state.root = p.session.state.root ∧ timeOf session = timeOf p.session ∧
        session.state.poisoned = p.session.state.poisoned) ∧
    ∀ wall monotonic session, p.ticks hash wall monotonic = .ok session →
      waits session = waits p.session ∧ session.carried = p.session.carried ∧
        session.state.root = p.session.state.root ∧ timeOf session = wall ∧
        session.state.poisoned = p.session.state.poisoned

/-- What a run of the commands that wait installs is what the reviewed run makes of those that have
waited longest: from the call on that replaces CURRENT, whatever comes of it. So no failure, no end
of the process + no power loss brings back what nobody asked for: the state that `Recovers` +
`Shows` let come back as the one in flight is this one (`Run.notes`). -/
def Aims : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (w : World) (p : Process)
      (run : Run) (stopped : Fvapi.Store.DevRuntime.Native.State)
      (waiting : Fvapi.Store.DevRuntime.Native.Waiting), HashShape hash →
    Component root.name → Reachable hash root w → w.process = some p → p.run = some run →
    run.operation = .drains → run.waits hash = .ok (some (stopped, waiting)) →
    selects (FvapiRef.Store.NativeCalls.callOf waiting.request) = true ∨
      (run.heard.any fun call => selects call.1) = true →
    ∃ target count address outcomes, run.target = some target ∧
      Made hash p.session run.heard (((waits p.session).take count).map (·.2)) address
        (toState target.state) outcomes ∧
      ∀ logical ∈ logicalRefs (toState target.state),
        address logical = toAddress target.data.address logical

/-- A run of what waits is over. It has taken the longest-waiting commands, one at least, each is
answered once, under its ticket, the others wait on. What it has made of them = `Made`. If it has
not failed, that state is the one that readers see from now on + its answers show the records of
this very root. Where nothing has changed that is the old root; a new one represents its state under
the settings' own limits, its indexes' tails no longer than they allow (R9). If it has failed, every
answer tells the command's own error or that the store has stopped (`Stops` says what then holds).
Of what it has made a power loss may then bring back all, where the answers say `indeterminate`, or
nothing, where they say `known_not_committed`: so it is this very state that the errors tell of. A
store that had failed before answers `unavailable`. -/
def Decides : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (root : Fvapi.Sys.Files.RootPath) (w next : World)
      (p after : Process) (ended : Ended), HashShape hash → Component root.name →
    Reachable hash root w → Step hash root w next → w.process = some p → next.process = some after →
    next.past = ended :: w.past → ended.operation = .drains →
    let count := ended.answers.length
    let taken := (waits p.session).take count
    ended.answers.map (·.1) = taken.map (·.1) ∧ (waits p.session ≠ [] → ended.answers ≠ []) ∧
    waits after.session = (waits p.session).drop count ∧
    after.session.carried = p.session.carried.drop count ∧
    if p.session.state.poisoned then after.session.state.poisoned = true ∧
      ∀ answer ∈ ended.answers,
        answer.2 = jsonObject [("error", jsonObject [("tag", .str "unavailable")])]
    else count ≤ (admitted p.session).length ∧
    ∃ address state outcomes,
      Made hash p.session ended.heard (taken.map (·.2)) address state outcomes ∧
      if after.session.state.poisoned then
        ended.answers.map (·.2) = outcomes.map (halted
          (if ended.heard.any fun call => selects call.1 then "indeterminate"
            else "known_not_committed")) ∧
        next.record.inFlight =
          (if ended.heard.any fun call => selects call.1 then some state else none)
      else ∃ stands, after.session.state.root = some stands ∧ toState stands.state = state ∧
        ((p.session.state.root.map fun root => toState root.state) = some state →
          after.session.state.root = p.session.state.root) ∧
        ((p.session.state.root.map fun root => toState root.state) ≠ some state →
          Representation (Convert.hash hash) (toLimits p.settings.limits) state
            (toAddress stands.data.address) (Convert.world stands.data.world)
            ⟨toDigest stands.reference.digest, stands.reference.bytes⟩) ∧
        (∀ logical ∈ logicalRefs state,
          address logical = toAddress stands.data.address logical) ∧
        RelatedLists (Tells (toAddress stands.data.address) (Convert.world stands.data.world))
          outcomes (ended.answers.map (·.2))

end Answers

/-! ## What the store's readers are told (O7 *Readers*, R8): over every order of the readers' holds
of the lock + any clock. Tested, not claimed (§ 5): that `Fvapi/Store/Engine.lean` makes its holds
of these functions, one after the other, on the newest root, that it hands on what they return +
draws as long as one more candidate is asked for, a closing or failed store's refusals. Which
matches a list holds, in which order, + why it is refused = U5's, the order of rows U13's. -/
section Readers

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreReads
open FvapiSpec.StoreModel (toBytes toDigest toLimits toPage)
open FvapiSpec.StoreHistory (readable)
open Fvapi.Json (Value)
open Fvapi.Store (BoundCollection PageQuery ReadPin SealedRoot)

/-- A view is of the root that the store showed as it was taken, whatever comes after: its state,
its generation's record, the place of every fact, every object. An object is read exactly where
records lead to it from there, then as it is stored: the closure is the reviewed one
(`Stands`). -/
def Views : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (root : SealedRoot) (pin : ReadPin), Ground hash dir limits engine →
    Viewed limits engine (Shown hash dir) root pin →
    pin.root.state = root.state ∧ pin.root.reference = root.reference ∧
    pin.root.data.address = root.data.address ∧ pin.root.data.observe = root.data.observe ∧
    pin.bytes = viewBytes root ∧
    ∀ reference, ObjectTold (Convert.hash hash) root reference
      (Fvapi.Store.readSelectedObject hash pin reference)

/-- A page of a collection without cursors = the page at this position of what the reviewed read
finds in the root, in V13's words, or its refusal. Another collection or a name that is none, a
budget that is no number, a position or an owner where the collection has no use for one: refused.
-/
def Lists : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (root : SealedRoot) (pin : ReadPin) (query : PageQuery) (position : Nat)
      (owner : Option Fvapi.Store.BlobRef), Ground hash dir limits engine →
    Viewed limits engine (Shown hash dir) root pin →
    (∀ collection, collectionName collection = query.collection →
      collectionPurpose collection = none → owner = none →
      (collection = .changes → position = 0) → query.budget ≤ maxNumber →
      ∃ snapshot result, Seen engine root snapshot ∧
        PageRead (SnapshotRead (Convert.hash hash) (readable limits) (ownOrder []) snapshot
          (asked query collection)) position query.limit query.budget
          (listSize snapshot.state (asked query collection) position) result ∧
        pin.list hash query position owner =
          result.map (listText snapshot.state (asked query collection) position)) ∧
    ((∀ collection, collectionName collection = query.collection →
        collectionPurpose collection ≠ none ∨ owner ≠ none ∨
          collection = .changes ∧ position ≠ 0 ∨ maxNumber < query.budget) →
      pin.list hash query position owner = .error (.semantic .invalid))

/-- A first page of a collection that cursors go through likewise, its number + its cursor still
open. -/
def Firsts : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine number : String) (root : SealedRoot) (pin : ReadPin) (query : PageQuery)
      (position : Nat) (owner : Option Fvapi.Store.BlobRef), Ground hash dir limits engine →
    Hex 32 number → Viewed limits engine (Shown hash dir) root pin →
    (∀ collection, collectionName collection = query.collection →
      collectionPurpose collection ≠ none → (owner ≠ none → matching collection) →
      position = 0 → query.budget ≤ maxNumber →
      (∃ chosen snapshot result, Seen engine root snapshot ∧
        PageRead (SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen) snapshot
          (asked query collection)) 0 query.limit query.budget
          (cursorSize snapshot.state (asked query collection) engine number 0) result ∧
        (pin.first hash query position owner).map (fun opened => toPage opened.2) = result) ∨
      matching collection ∧ ∃ error, pin.first hash query position owner = .error error) ∧
    ((∀ collection, collectionName collection = query.collection →
        collectionPurpose collection = none ∨ owner ≠ none ∧ ¬ matching collection ∨
          position ≠ 0 ∨ maxNumber < query.budget) →
      pin.first hash query position owner = .error (.semantic .invalid))

/-- Every page that is told belongs to one reading of one collection, in the root in which its first
page opened it: all pages told of that opening are pages of the same items, each at its place, in
V13's words, its whole text counted against its budget, with a cursor exactly where more follows. -/
def Pages : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (cell : Cell), Ground hash dir limits engine →
    Cells hash limits engine (Shown hash dir) cell →
    ∀ one ∈ cell.told, ∃ snapshot collection chosen items,
      let query := asked one.opening.query collection
      let size := cursorSize snapshot.state query engine one.opening.number
      Shown hash dir one.opening.root ∧ Seen engine one.opening.root snapshot ∧
      collectionName collection = one.opening.query.collection ∧
      (∀ found, one.opening.found = some found → matching collection ∧ chosen = found) ∧
      SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen) snapshot query
        (.ok items) ∧
      ∀ told ∈ cell.told, told.opening = one.opening →
        told.query.caller = query.caller ∧ told.query.filter = query.filters ∧
        told.query.collection = one.opening.query.collection ∧
        ∃ page, PageExact items told.position told.query.limit told.query.budget
            (size told.position items.length) page ∧
          told.value = cursorText snapshot.state query engine one.opening.number told.position page
            told.next ∧
          (FvapiSpec.Json.canonical told.value).length =
            size told.position items.length page.items page.next.isSome ∧
          (told.next.isSome ↔ page.next.isSome) ∧ ∀ handle, told.next = some handle → Hex 32 handle

/-- So a reader who goes on until no cursor is told has had every item once, in their order: what
the reviewed read finds in the root of the first page, whatever was committed meanwhile. -/
def Whole : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (cell : Cell) (opening : Opening) (trail : List Told),
    Ground hash dir limits engine → Cells hash limits engine (Shown hash dir) cell →
    Trail 0 trail → (∀ page ∈ trail, page ∈ cell.told ∧ page.opening = opening) →
    ∃ snapshot collection chosen, Shown hash dir opening.root ∧ Seen engine opening.root snapshot ∧
      collectionName collection = opening.query.collection ∧
      (∀ found, opening.found = some found → matching collection ∧ chosen = found) ∧
      SnapshotRead (Convert.hash hash) (readable limits) (ownOrder chosen) snapshot
        (asked opening.query collection)
        (.ok (trail.map fun page => arrayAt page.value "items").flatten)

/-- A cursor works until its time is over, as often as it is used, for what its page was asked for
alone (its limits apart): it leads to that page's collection, to the place where that page ended.
Any other is refused. -/
def Follows : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (cell : Cell) (query : PageQuery) (handle : String) (now : Nat),
    Ground hash dir limits engine → Cells hash limits engine (Shown hash dir) cell →
    let found := cell.reads.resume engine handle query.caller query.collection query.filter none now
    (∀ page over, (page, over) ∈ cell.good → page.next = some handle → now < over →
      query.caller = page.query.caller → query.collection = page.query.collection →
      query.filter = page.query.filter →
      ∃ bound, found = .ok (bound, page.ends) ∧
        bound.context.collectionId = page.opening.number) ∧
    ((∀ page over, (page, over) ∈ cell.good → page.next = some handle → now < over →
        (query.caller, query.collection, query.filter) ≠
          (page.query.caller, page.query.collection, page.query.filter)) →
      found = .error (.semantic .invalid))

/-- Who brings a cursor alone goes on with it on the route of its own collection (C22), with what
its page was asked for (`Follows` says where to); any other route refuses it, + every one a cursor
that is not good. -/
def Routes : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (cell : Cell) (route handle : String),
    Ground hash dir limits engine → Cells hash limits engine (Shown hash dir) cell →
    let found := cell.reads.about route handle
    (∀ page over, (page, over) ∈ cell.good → page.next = some handle →
      ∃ collection purpose, collectionName collection = page.query.collection ∧
        collectionPurpose collection = some purpose ∧
        (route = PurposeRoute purpose → found = .ok (page.query.collection, page.query.filter)) ∧
        (route ≠ PurposeRoute purpose → found = .error (.semantic .invalid))) ∧
    (¬ cell.uses handle → found = .error (.semantic .invalid))

/-- A reader is refused exactly where one of the causes named is there, for the first of them: a
view, a page behind a cursor, a chosen page (`hindrances`). The cursor of a page that is told is the
first of the candidates drawn that no good one has; one more is asked for only where each of them is
taken. -/
def Grants : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (cell : Cell), Ground hash dir limits engine →
    Cells hash limits engine (Shown hash dir) cell →
    (∀ root number, Shown hash dir root → FirstOf [
        (∃ view ∈ cell.views, view.1 = numeral number, .semantic .invalid),
        (limits.pinnedBytes < cell.usage.pinnedBytes + viewBytes root, .busy "pinned_bytes")]
      (refusalOf (cell.reads.view limits engine number root))) ∧
    (∀ query behind bound position, (query, behind, bound, position) ∈ cell.resumed → FirstOf [
        (query.limit = 0 ∨ 1000 < query.limit ∨ query.budget = 0 ∨ maxNumber < query.budget,
          .semantic .invalid)]
      (refusalOf (bound.page hash position query.limit query.budget))) ∧
    ∀ query behind opening bound position page now drawn,
      Chosen hash limits engine (Shown hash dir) cell query behind opening bound position page →
      let placed := cell.reads.place limits (behind.bind Told.next) bound position page now drawn
      FirstOf (hindrances limits cell behind opening page now drawn) (refusalOf placed) ∧
      (placed = .ok none → page.next ≠ none ∧ ∀ handle ∈ drawn, cell.uses handle) ∧
      ∀ reads value handle, placed = .ok (some (reads, value)) →
        member value "next_cursor" = some (.str handle) →
        ∃ taken rest, drawn = taken ++ handle :: rest ∧ (∀ other ∈ taken, cell.uses other) ∧
          ¬ cell.uses handle

/-- The sixteen bytes that a cursor is drawn from are those that the reviewed draw brings (S16),
over short answers + signals, from a kernel that gives no more than it is asked for; at the 1,040th
call at the latest they are there or refused. -/
def Draws : Prop :=
  ∀ calls state, Drawing calls state →
    (∀ call ∈ calls, (∃ code, call.2 = .errno code) ∨
      ∃ count bytes, call = (.random count, .bytes bytes) ∧ bytes.length ≤ count) →
    (∀ draw, state = .ok draw → calls.length < 1040) ∧
    (∀ bytes, state = .error (some bytes) →
      FvapiSpec.StoreServe.Drew 0 [] calls [.candidate (Fvapi.Hash.hex bytes)]) ∧
    (state = .error none → FvapiSpec.StoreServe.Drew 0 [] calls [.unavailable])

/-- What views + cursors keep in memory, by their charges, stays within the store's limits. Nothing
else is kept for readers: one entry for each view in hand, one for each good cursor, one collection
for all cursors of an opening. Beside it stands what a reader who goes on from a cursor has in hand
once its time is over, until the page is told (U7 admits such readers). -/
def Within : Prop :=
  ∀ (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (limits : Fvapi.Store.Limits)
      (engine : String) (cell : Cell), Ground hash dir limits engine →
    Cells hash limits engine (Shown hash dir) cell →
    UsageFits (toLimits limits) cell.usage {} ∧
    cell.reads.pins.map (fun pin => (pin.id, pin.bytes)) =
      (cell.views.map fun view => (view.1, viewBytes view.2)).reverse ∧
    cell.reads.released = [] ∧
    cell.reads.cursors.map (some ·.handle) = (cell.good.map (·.1.next)).reverse ∧
    (cell.reads.collections.map (·.context.collectionId)).Nodup ∧
    ∀ bound ∈ cell.reads.collections, ∃ page ∈ cell.good,
      page.1.opening.number = bound.context.collectionId

end Readers

end FvapiSelf.StoreNative
