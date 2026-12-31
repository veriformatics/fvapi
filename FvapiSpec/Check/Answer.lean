import Fvapi.Check.Certify
import Fvapi.Serve.Checking
import Fvapi.Serve.Giving
import FvapiSpec.Check
import FvapiSpec.Client
import FvapiSpec.Serve

/-! What a check comes to on the service's side (`docs/contracts/U10-check.md` C–F, H5–H9): how its
verdict is known, what stands behind a certificate, what the store is given, what the caller is
told, which bytes a name gives. -/
namespace FvapiSpec.Check

open Fvapi.Check (Ask Done Errand Job Known Made Tried)
open Fvapi.Json (Value)
open Fvapi.Store (SealedRoot)
open Fvapi.Store.Session (Source)
open Fvapi.Verify (KernelResult Profile)
open FvapiSpec.Store
open FvapiSpec.Store.Formats (Convert.hash Convert.kind)
open FvapiSpec.StoreModel (toBytes toState)

/-! ## The request (E1) -/

/-- What the route hands on: a body of 65,536 bytes at most; on record go who sent it, by his key,
when, + that very body. -/
structure Proper (hash : Fvapi.Store.Hash) (ask : Ask) : Prop where
  id : ∀ id ∈ ask.id, ScalarDenotes .ident (.str id)
  spec : ScalarDenotes .ident (.str ask.spec)
  revision : 1 ≤ ask.revision ∧ ask.revision ≤ maxNumber
  input : ask.input.size ≤ 65536
  record : ∃ (founder : Fvapi.Serve.Founder) (captures query : ByteArray) (now : Nat),
    founder.Fine ∧ now ≤ maxNumber ∧ captures.size ≤ maxNumber ∧ query.size ≤ maxNumber ∧
      Serve.Records hash founder "check" "bytes" captures query ask.input now ask.context
        ask.sources

/-- The entry's own checker. -/
def checker (entry : Entry) : Value := field entry.payload "checker"

/-- What a state has of the entry that is asked for, in this revision, with a checker for this
specification; or the first thing that is not there (E2). -/
inductive Meets (state : State) (ask : Ask) : Except Fvapi.Wire.Failure Entry → Prop
  | noEntry : (∀ entry ∈ state.entries, ask.id ≠ some entry.identity.id) →
      Meets state ask (.error .missingEntry)
  | noRevision {other : Entry} : other ∈ state.entries → ask.id = some other.identity.id →
      (∀ entry ∈ state.entries, ask.id = some entry.identity.id →
        entry.identity.revision ≠ ask.revision) →
      Meets state ask (.error .checkerBindingMismatch)
  | noChecker {entry : Entry} : entry ∈ state.entries → ask.id = some entry.identity.id →
      entry.identity.revision = ask.revision → member entry.payload "checker" = none →
      Meets state ask (.error .noChecker)
  | otherChecker {entry : Entry} : entry ∈ state.entries → ask.id = some entry.identity.id →
      entry.identity.revision = ask.revision → (member entry.payload "checker").isSome →
      textAt (checker entry) "spec_id" ≠ ask.spec →
      Meets state ask (.error .checkerBindingMismatch)
  | found {entry : Entry} : entry ∈ state.entries → ask.id = some entry.identity.id →
      entry.identity.revision = ask.revision → (member entry.payload "checker").isSome →
      textAt (checker entry) "spec_id" = ask.spec → Meets state ask (.ok entry)

/-! ## How the verdict is known (D4) -/

/-- The words that say no to a certificate; every other one says that nobody knows. -/
def Refusal (cause : String) : Prop :=
  cause = "kernel_rejected" ∨ cause = "challenge_mismatch" ∨ cause = "forbidden_axiom"

/-- By what was tried of a certificate, if anything was. -/
inductive KnownBy : Option Tried → Known → Prop
  | nothing : KnownBy none .compiled
  | refused {tried : Tried} {cause : String} : cause ∈ tried.causes → Refusal cause →
      KnownBy (some tried) .failed
  | certificate {tried : Tried} {sha256 : String} : tried.causes = [] →
      tried.sha256 = some sha256 → Hex 64 sha256 → KnownBy (some tried) (.certificate sha256)
  | unsettled {tried : Tried} : (∀ cause ∈ tried.causes, ¬Refusal cause) →
      ¬(tried.causes = [] ∧ ∃ sha256, tried.sha256 = some sha256 ∧ Hex 64 sha256) →
      KnownBy (some tried) .compiled

/-- The same profile, where no checker may take longer than `left` ms, or more than 8 GiB. -/
def cut (profile : Profile) (left : Nat) : Profile :=
  { profile with
    comparatorMs := min profile.comparatorMs left
    memoryBytes := 8589934592
    kernels := profile.kernels.map fun one => { one with timeoutMs := min one.timeoutMs left } }

/-- What a certificate may rest on. -/
def usual : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- The maker was given the checker as this archive's export has it, these bytes, this answer, three
axioms; so it answered. -/
def Ordered (state : String) (profile : Profile) (errand : Errand) (input : ByteArray)
    (verdict : FvapiKit.Verdict) (output : Value) (ready : Fvapi.Client.Ready)
    (whole : String × Nat) : Client.Exchange :=
  ⟨.certify {
      checker := errand.checker, input, verdict, output
      permitted := usual
      targets := profile.comparatorTargets }
    (state ++ "/programs/" ++ errand.archive ++ "/export") profile errand.release,
    (ready, some whole)⟩

section

variable (state : String) (profile : Profile) (errand : Errand) (input : ByteArray)
  (verdict : FvapiKit.Verdict) (output : Value)

/-- What stands behind a certificate's name: seven questions, all asked by the process that made
it (`log`), in this order: the maker made it for this very answer; there was time left; comparator
+ kernels, each cut down to that time, said yes to it, no to a false theorem; that very one was
laid in its place. -/
structure Backed (log : Client.Log) (sha256 : String) (trial : Client.Trial)
    (runs : List KernelResult) : Prop where
  name : trial.name = "FvapiCertificate.answer"
  permitted : trial.permitted = usual
  release : trial.release = errand.release
  whole : trial.whole.1 = sha256 ∧ trial.whole.2 ≤ 16777216
  steps : log.length = 7
  log : ∃ judged time, time < errand.until' ∧ trial.profile = cut profile (errand.until' - time) ∧
    log = judged ++ [⟨.place state sha256, .ok (some trial.whole)⟩] ∧
    trial.Holds judged (fun ready => [Ordered state profile errand input verdict output ready
      trial.whole, ⟨.clock, time⟩]) runs

/-- One was made for this very answer, + in the time that was left a checker said this no to it. -/
def Refused (log : Client.Log) (cause : String) : Prop :=
  ∃ ready whole time order checks rest,
    log = Ordered state profile errand input verdict output ready whole :: ⟨.clock, time⟩ :: rest ∧
    ready.made.toOption.isSome ∧ time < errand.until' ∧ ⟨.check order, checks⟩ ∈ rest ∧
    order.sha256 = whole.1 ∧ order.profile = cut profile (errand.until' - time) ∧
    Client.Denies order.profile checks cause

end

/-- Whatever was asked in this log, the world did its part: the maker made a certificate that is not
too long, on a host as the profile has it, in time; its files are the ones that it told of + stayed
so; comparator + kernels said yes; it got its place. (Lean's two readers of names are a part of it:
neither reduces, every certificate shows what they make of this one.) -/
def Willing (errand : Errand) (log : Client.Log) : Prop :=
  ∃ (made : Fvapi.Client.Made) (whole : String × Nat) (sums : Fvapi.Client.Sums),
    made.name = "FvapiCertificate.answer" ∧
    Lean.Syntax.decodeNameLit ("`" ++ made.name) = some `FvapiCertificate.answer ∧
    made.name.toName = `FvapiCertificate.answer ∧ (∀ text ∈ made.permitted, text ∈ usual) ∧
    whole.2 ≤ 16777216 ∧ sums.whole = some whole ∧ sums.challenge.isSome ∧ sums.canary.isSome ∧
    sums.orders = (some (Client.comparing made.name made.permitted),
      some (Client.comparing made.canary made.permitted)) ∧
    ∀ one ∈ log, match one with
      | ⟨.certify .., answer⟩ => answer = (⟨.ok made, [], []⟩, some whole)
      | ⟨.clock, time⟩ => time < errand.until'
      | ⟨.sums, answer⟩ => answer = sums
      | ⟨.check order, checks⟩ =>
        (∃ runs, Client.Convinces order.profile checks runs) ∧ checks.copy = some whole
      | ⟨.place .., answer⟩ => answer = .ok (some whole)
      | _ => True

/-! ## What goes on record -/

/-- The bytes of a value's canonical text. -/
def text (value : Value) : ByteArray := ⟨(Json.canonical value).toArray⟩

/-- Bytes by their digest + their size. -/
def ref (hash : Fvapi.Store.Hash) (bytes : ByteArray) : BlobRef := ⟨⟨(hash bytes).hex⟩, bytes.size⟩

/-- What the store has of a certificate: its name. It lies beside the store (F1). -/
def named (sha256 : String) : ByteArray :=
  text (jsonObject [("export_sha256", .str sha256), ("format", .str "fvapi.certificate.v1")])

/-- The certificate's record, where there is one. -/
def certificate : Known → List ByteArray
  | .certificate sha256 => [named sha256]
  | _ => []

def verification (hash : Fvapi.Store.Hash) : Known → CheckVerification
  | .certificate sha256 => .certificate (ref hash (named sha256))
  | .compiled => .compiled
  | .failed => .failed

/-- The basis of a command that is made over the very state which it is applied to. -/
def own (state : State) : Basis := ⟨state.store, state.generation, state.counters.operation,
  state.counters.operation, state.counters.catalog⟩

def contextOf (ask : Ask) (content : Value) : Context :=
  ⟨StoreServe.actorAt (field ask.context "actor"), numberAt ask.context "received_ms", content⟩

/-- The check that the writer decides (C04): this entry's checker on these bytes, with this verdict,
this output, how it is known; its coverage is the entry's own. -/
def recorded (hash : Fvapi.Store.Hash) (ask : Ask) (state : State) (entry : Entry) (made : Made)
    (content offered : Value) : Store.Check where
  context := contextOf ask content
  basis := own state
  expectedCatalog := state.counters.catalog
  entry := entry.identity
  spec := ask.spec
  input := ref hash ask.input
  output := ref hash (text made.output)
  accept := made.verdict = .accept
  full := textAt (checker entry) "coverage" = "full"
  verification := verification hash made.known
  issuance := offered

/-- The status + the word for what is not there. -/
def refusal : Fvapi.Wire.Failure → Nat × String
  | .missingEntry => (404, "unknown_entry")
  | .noChecker => (409, "no_checker")
  | _ => (409, "unknown_entry")

/-- The refusal that the writer keeps (C08). -/
def refused (ask : Ask) (state : State) (why : Fvapi.Wire.Failure) (content : Value) :
    SemanticFailure where
  context := contextOf ask content
  route := "check"
  status := (refusal why).1
  outcome := (refusal why).2
  basis := own state

/-- A command has its form, + with what its references lead to (`offered` = its receipt's payload,
if it has one) it stands for this over the state itself. -/
def Stands (hash : Fvapi.Store.Hash) (ask : Ask) (state : State) (command : Value)
    (offered : Option Value) (meaning : (content : Value) → Command) : Prop :=
  (∃ schema, StoreServe.commandSchema command = some schema ∧ Denotes schema command) ∧
  ∀ load address content, load .requestContent (field ask.context "content") = .ok content →
    (∀ receipt ∈ offered, load .deliveryReceipt (field command "issuance") = .ok receipt) →
    StoreServe.commandAt (Convert.hash hash) load address state command = .ok (meaning content)

/-- The references to the records that come with a command lead to them. -/
def Held (hash : Fvapi.Store.Hash) (sources : List Source)
    (load : Kind → Value → Except DecisionError Value) : Prop :=
  ∀ record ∈ sources, ∀ kind bytes payload, record = .record kind bytes →
    RecordEncoding (Convert.kind kind) payload (toBytes bytes) →
    load (Convert.kind kind)
      (refValue ⟨Convert.kind kind, ⟨(hash bytes).hex⟩, bytes.size⟩) = .ok payload

/-! ## What is told (E4) -/

/-- How the verdict is known, in the words of the page. -/
def label : Known → Value
  | .certificate sha256 => jsonObject [("status", .str "kernel_certificate"),
      ("label", .str "kernel certificate"), ("certificate", jsonObject [
        ("export_sha256", .str sha256), ("path", .str ("/v1/bundles/" ++ sha256))])]
  | .compiled => jsonObject [("status", .str "compiled_evaluation"),
      ("label", .str "compiled evaluation (trusts the Lean compiler)")]
  | .failed => jsonObject [("status", .str "failed"), ("label", .str "verification failed")]

def reply (hash : Fvapi.Store.Hash) (ask : Ask) (entry : Entry) (made : Made) : Value :=
  jsonObject [("verdict", .str (Client.word made.verdict)), ("output", made.output),
    ("input_sha256", .str (hash ask.input).hex), ("verification", label made.known),
    ("coverage", field (checker entry) "coverage"), ("entry", .str entry.identity.id),
    ("revision", .int entry.identity.revision), ("bundle", Lookup.bundleText entry.payload)]

/-! ## A run (E2–E5) -/

/-- What was done, one after the other. -/
inductive Event where
  /-- Is the request's time not over + the service not stopped? -/
  | still (yes : Bool)
  | looked (root : SealedRoot)
  /-- A worker had this order + these bytes; what came of it. -/
  | worked (job : Job) (input : ByteArray) (done : Done)
  /-- Over the root of its own turn the store was given this command, with the objects that it
  names; what it said. -/
  | submitted (root : SealedRoot) (sources : List Source) (command : Value)
      (answer : Option Fvapi.Store.Engine.Answer)

/-- What a command of its own comes to: it never has its turn (without an error: nobody is left who
would say), or one over this root, + the store's word for what is made there. -/
inductive Turn where
  | never (error : Option Fvapi.Store.RuntimeError)
  | over (root : SealedRoot) (answer : Option Fvapi.Store.Engine.Answer)

/-- What everything outside does in the course of a check, by what was done before. -/
structure Course where
  still : List Event → Bool
  look : List Event → Except Fvapi.Store.RuntimeError SealedRoot
  work : List Event → Job → ByteArray → Done
  turn : List Event → Turn

/-- Answers by the course + writes down what was done. -/
def scripted (course : Course) : Fvapi.Serve.Checking.Means (StateM (List Event)) where
  still := do
    let yes := course.still (← get)
    modify (· ++ [.still yes])
    return yes
  look f := do
    match course.look (← get) with
    | .error error => return .error error
    | .ok root => modify (· ++ [.looked root]); return .ok (f root)
  work job input := do
    let done := course.work (← get) job input
    modify (· ++ [.worked job input done])
    return done
  record _ make := do
    match course.turn (← get) with
    | .never none => return .ok none
    | .never (some error) => return .error error
    | .over root answer => match make root with
      | .error error => return .ok (some (.refused error))
      | .ok (sources, command) =>
        modify (· ++ [.submitted root sources command answer])
        return .ok answer
  tell _ _ := return
  note _ := return

/-- Its roots are those that the store below `dir` shows. -/
def Course.Honest (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (course : Course) :
    Prop := ∀ log, (∀ root, course.look log = .ok root → StoreReads.Shown hash dir root) ∧
  ∀ root answer, course.turn log = .over root answer → StoreReads.Shown hash dir root

/-- The roots that were looked at. -/
def seen (log : List Event) : List SealedRoot :=
  log.filterMap fun | .looked root => some root | _ => none

/-- This root comes behind those that were looked at: what they had it has too. Once more than
`calm` looks were taken, it has of the entry that is asked for just what the last of them had. -/
def Later (ask : Ask) (calm : Nat) (log : List Event) (root : SealedRoot) : Prop :=
  (∀ before ∈ seen log, ∀ entry ∈ (toState before.state).entries,
    entry ∈ (toState root.state).entries) ∧
  ∀ last, calm < (seen log).length → (seen log).getLast? = some last → ∀ entry : Entry,
    ask.id = some entry.identity.id →
      (entry ∈ (toState root.state).entries ↔ entry ∈ (toState last.state).entries)

/-- So far each root that was looked at is one that the store below `dir` shows, + came behind those
before it. -/
def Passed (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (ask : Ask) (calm : Nat)
    (log : List Event) : Prop :=
  ∀ before root after, log = before ++ .looked root :: after →
    StoreReads.Shown hash dir root ∧ Later ask calm before root

/-- Everything outside does its part. Whatever else the store takes in meanwhile, other checks,
requests, entries: what was there stays, + from some look on nobody admits another revision of the
entry that is asked for. Of what comes behind a past that no store has nothing is said. -/
structure Course.Good (hash : Fvapi.Store.Hash) (dir : Fvapi.Sys.Files.RootPath) (ask : Ask)
    (calm : Nat) (course : Course) : Prop where
  still : ∀ log, course.still log = true
  look : ∀ log, Passed hash dir ask calm log → ∃ root, course.look log = .ok root ∧
    StoreReads.Shown hash dir root ∧ Later ask calm log root
  turn : ∀ log, Passed hash dir ask calm log → ∃ root said generation,
    course.turn log = .over root (some (.settled said generation)) ∧ member said "error" = none ∧
      StoreReads.Shown hash dir root ∧ Later ask calm log root
  work : ∀ log job input, ∃ ended line tried verdict output,
    course.work log job input = .ran ended line tried ∧ ended.why = none ∧
      Line verdict output line ∧ (text output).size ≤ 65536

/-- The store has kept the command: its word for it has no error. -/
def Event.kept : Event → Prop
  | .submitted _ _ _ (some (.settled told _)) => member told "error" = none
  | _ => False

/-- The store refused the command unread, for a basis that is no longer its own: nothing of it can
be on record. -/
def Stale : Option Fvapi.Store.Engine.Answer → Prop
  | some (.refused error) => textAt error "tag" = "stale_basis"
  | _ => False

/-- An answer that a worker brought behind `before`: the program of the entry's checker ended as it
should, its one line gives verdict + output, whose text has 65,536 bytes at most; what was tried of
a certificate tells how that is known. `budget` = the ms that a certificate may take. -/
def Brought (budget : Nat) (ask : Ask) (before : List Event) (entry : Entry) (made : Made) : Prop :=
  ∃ ended line tried, .worked {
      archive := textAt (field entry.payload "archive") "sha256"
      checker := textAt (checker entry) "declaration"
      bytes := ask.input.size
      budget } ask.input (.ran ended line tried) ∈ before ∧
    ended.why = none ∧ Line made.verdict made.output line ∧ (text made.output).size ≤ 65536 ∧
    KnownBy tried made.known

/-- What a check gives the store over the root of its own turn, + the reply that goes with it: the
refusal that holds of this very root, or the answer that a worker brought, with the receipt for what
it offers. -/
inductive Submits (hash : Fvapi.Store.Hash) (budget : Nat) (ask : Ask) (before : List Event)
    (root : SealedRoot) : List Source → Value → Nat × Value → Prop
  | refusal {why : Fvapi.Wire.Failure} {command : Value} {detail : String} :
      Meets (toState root.state) ask (.error why) → detail.utf8ByteSize ≤ 4096 →
      Stands hash ask (toState root.state) command none (fun content =>
        .semanticFailure (refused ask (toState root.state) why content)) →
      Submits hash budget ask before root ask.sources command ((refusal why).1,
        .obj [("detail", .str detail), ("error", .str (refusal why).2)])
  | answer {entry : Entry} {made : Made} {seen : SealedRoot} {receipt : ByteArray}
      {offered command : Value} : Meets (toState root.state) ask (.ok entry) →
      Brought budget ask before entry made → .looked seen ∈ before →
      Lookup.Offers (Convert.hash hash) ask.context
        ((certificate made.known).map (Serve.blob hash)) (toState seen.state) entry offered command
        (toBytes receipt) →
      Stands hash ask (toState root.state) command (some offered) (fun content =>
        .check (recorded hash ask (toState root.state) entry made content offered)) →
      Submits hash budget ask before root (ask.sources ++ .blob (text made.output) ::
          (certificate made.known).map .blob ++ [.record .deliveryReceipt receipt]) command
        (200, reply hash ask entry made)

/-! ## Which bytes a name gives (F3) -/

/-- An answer of this caller rests on the certificate of this name. -/
def Owns (hash : Fvapi.Store.Hash) (state : State) (caller sha256 : String) : Prop :=
  ∃ answer ∈ state.answers, answer.caller = caller ∧ ∃ entry spec input output accept full,
    answer.result = .check entry spec input output accept full
      (.certificate (ref hash (named sha256)))

/-- The newest root + the files beside the store, as they are for one request. -/
def shelved (seen : Except Fvapi.Store.RuntimeError SealedRoot)
    (files : Fvapi.Serve.Giving.Beside → String → Option Nat → Except String ByteArray) :
    Fvapi.Serve.Giving.Shelf Id where
  look f := seen.map f
  file := files

end FvapiSpec.Check
