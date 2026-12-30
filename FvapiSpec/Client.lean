import Fvapi.Client.Curl
import Fvapi.Verify.Replay.Decision
import FvapiSpec.Bundle
import FvapiSpec.DigestAnswer
import FvapiSpec.Policy
import FvapiSpec.Profile
import FvapiSpec.Wire

/-! What the client's commands say + ask for, whatever the world answers them (contract
`docs/contracts/U9-client.md`). Two functions of the program stand in here with the meaning that
their own tests give them: `Settings.readProfile` (what the file of a profile says) +
`FvaRecheck.Regex` (where a pattern of a profile is found). -/
namespace FvapiSpec.Client

open Fvapi.Bundle (Bytes Bundle Export)
open Fvapi.Client
open Fvapi.Json (Value)
open Fvapi.Verify (KernelResult KernelSpec KernelStatus Profile)

/-! ## A run -/

/-- One question to the world + its answer. -/
structure Exchange where
  question : Ask
  answer : question.Answer

abbrev Log := List Exchange

/-- With these answers the flow asks these questions, in this order, + ends so: with a value, or cut
short by what it has to tell. -/
inductive Runs {α : Type} : Flow α → Log → Except Told α → Prop
  | done {value : α} : Runs (.done value) [] (.ok value)
  | stop {told : Told} : Runs (.stop told) [] (.error told)
  | ask {question : Ask} {next : question.Answer → Flow α} {answer : question.Answer} {log : Log}
      {result : Except Told α} :
      Runs (next answer) log result → Runs (.ask question next) (⟨question, answer⟩ :: log) result

/-- What a run tells in the end, either way. -/
def Tells (flow : Flow Told) (log : Log) (told : Told) : Prop :=
  Runs flow log (.ok told) ∨ Runs flow log (.error told)

/-! ## The command line (D, E) -/

/-- What stands behind each option that is there. -/
abbrev Options := List (String × String)

/-- Each command's options; every one takes the word behind it. -/
def options : String → List String
  | "lookup" =>
    ["--spec", "--sha256", "--digest", "--challenge", "--theorem", "--axioms", "--profile"]
  | "fetch" => ["--revision", "-o"]
  | "verify" => ["--challenge", "--theorem", "--axioms", "--export", "--profile"]
  | _ => []

/-- What the words behind a command say: options, none twice, + words that are none. -/
inductive Words (known : List String) : List String → Options → List String → Prop
  | nothing : Words known [] [] []
  | option {name value : String} {words others : List String} {said : Options} :
      name ∈ known → said.lookup name = none → Words known words said others →
      Words known (name :: value :: words) ((name, value) :: said) others
  | other {word : String} {words others : List String} {said : Options} :
      word ∉ known → word.startsWith "-" = false → Words known words said others →
      Words known (word :: words) said (word :: others)

/-- The command, what its options say, its other words. -/
def Line (args : List String) (command : String) (said : Options) (others : List String) : Prop :=
  ∃ words, args = command :: words ∧ Words (options command) words said others

/-- The axioms that the caller permits, as texts: his list, else Lean's own three. Each item between
its commas is a name as Lean reads one behind a backtick, none is `sorryAx`; the empty text = no
axiom. -/
def Permitted (said : Options) (axioms : List String) : Prop :=
  let list := (said.lookup "--axioms").getD "propext,Classical.choice,Quot.sound"
  ∃ names : List Lean.Name, ``sorryAx ∉ names ∧
    (∀ name, name ∈ axioms.map String.toName ↔ name ∈ names) ∧
    (if list = "" then [] else list.splitOn ",").map
      (fun item => Lean.Syntax.decodeNameLit ("`" ++ item)) = names.map some

/-! ## His settings (A) -/

abbrev Variables := List (String × String)

/-- A directory of his: below the one that this variable names by an absolute path, else in his
home. -/
def folder (variables : Variables) (base inHome : String) : Option String :=
  ((variables.lookup base).filter (·.startsWith "/")).map (· ++ "/fvapi") <|>
    (variables.lookup "HOME").map (· ++ inHome)

/-- The file of a setting: the one that its variable names, else the one of this name with the
others. -/
def place (variables : Variables) (setting name : String) : Option String :=
  variables.lookup setting <|>
    (folder variables "XDG_CONFIG_HOME" "/.config/fvapi").map (· ++ "/" ++ name)

/-- What is in that file. One that a variable names has to be there, another one may be missing. -/
def Holds (log : Log) (variables : Variables) (setting name : String) : Option Bytes → Prop
  | some bytes => ∃ path, place variables setting name = some path ∧
      ⟨.text path, .bytes bytes⟩ ∈ log
  | none => variables.lookup setting = none ∧
      ∀ path, place variables setting name = some path → ⟨.text path, .missing⟩ ∈ log

/-- A file of one line: its text, a line feed behind it or none. -/
def Filed (bytes : Bytes) (text : String) : Prop :=
  bytes.data.toList = Bundle.words text ∨ bytes.data.toList = Bundle.words text ++ [10]

/-- A name or an address in digits, or one in brackets. -/
def Host (host : List Char) : Prop :=
  (1 ≤ host.length ∧ host.length ≤ 253 ∧ ∀ c ∈ host, c.isAlphanum ∨ c = '.' ∨ c = '-') ∨
    ∃ inner, host = '[' :: inner ++ [']'] ∧ 2 ≤ inner.length ∧ inner.length ≤ 45 ∧
      ∀ c ∈ inner, c ∈ "0123456789abcdefABCDEF:.".toList

/-- Where the key may go: to a host behind TLS, or to this very machine; no user, no path. -/
def Address (text : String) (secure : Bool) : Prop :=
  ∃ host port : List Char, text.toList =
      (if secure then "https://" else "http://").toList ++ host ++ port ∧ Host host ∧
    (secure = false → host = "127.0.0.1".toList ∨ host = "[::1]".toList) ∧
    (port = [] ∨ ∃ number, 1 ≤ number ∧ number ≤ 65535 ∧ port = ':' :: (toString number).toList)

/-- `fvapi_`, 12 hex digits, `_`, 64 hex digits (`U7-server.md` A1). -/
def Key (text : String) : Prop :=
  ∃ id secret : List Char, text.toList = "fvapi_".toList ++ id ++ '_' :: secret ∧
    id.length = 12 ∧ secret.length = 64 ∧ ∀ c ∈ id ++ secret, c ∈ "0123456789abcdef".toList

/-- The service as his variables say it, else the files of his settings. -/
structure Set (log : Log) (service : Service) : Prop where
  address : Address service.origin.text service.origin.secure
  key : Key service.key
  /-- One slash behind the address is dropped. Where he has no certificates of his own there is
  none. -/
  own : ∃ variables, ⟨.environment, variables⟩ ∈ log ∧
    (∃ slash ∈ ["", "/"], match variables.lookup "FVAPI_URL" with
      | some text => text = service.origin.text ++ slash
      | none => ∃ bytes, Holds log variables "FVAPI_URL" "url" (some bytes) ∧
          Filed bytes (service.origin.text ++ slash)) ∧
    (∃ bytes, Holds log variables "FVAPI_KEY_FILE" "key" (some bytes) ∧ Filed bytes service.key) ∧
    Holds log variables "FVAPI_CA" "ca.pem" service.authority

/-- The profile: the one that he names on the command line, else in his settings, else this
program's own. -/
def Chosen (hash : Bytes → String) (log : Log) (said : Options) (profile : Profile) : Prop :=
  match said.lookup "--profile" with
  | some path => ∃ bytes, ⟨.text path, .bytes bytes⟩ ∈ log ∧
      Settings.readProfile hash .caller bytes = .ok profile
  | none => ∃ variables file, ⟨.environment, variables⟩ ∈ log ∧
      Holds log variables "FVAPI_PROFILE" "profile.json" file ∧ (match file with
        | some bytes => Settings.readProfile hash .caller bytes
        | none => Settings.readProfile hash .service Settings.builtProfile.toUTF8) = .ok profile

/-- The Lean installation: the one that he names, else the usual one. -/
def Installed (log : Log) (release : String) : Prop :=
  ∃ variables, ⟨.environment, variables⟩ ∈ log ∧
    ⟨.release (variables.lookup "FVAPI_LEAN_SYSROOT"), .ok release⟩ ∈ log

/-! ## A request (B) -/

def Sha256 (text : String) : Prop := FvapiSpec.Wire.ScalarDenotes .sha256 (.str text)

/-- What a lookup asks for: the options' keys, or behind them the digest of the caller's own
statement. -/
def Keys (log : Log) (said : Options) (keys : List (String × String)) : Prop :=
  let named := [("--spec", "spec_id"), ("--sha256", "artifact_sha256"),
    ("--digest", "statement_digest")].filterMap fun (option, key) =>
      (said.lookup option).map fun text => (key, text)
  match said.lookup "--challenge" with
  | none => keys = named
  | some file => said.lookup "--digest" = none ∧ ∃ release stated,
      ⟨.state file (said.lookup "--theorem") release, .ok stated⟩ ∈ log ∧
        keys = named ++ [("statement_digest", stated.digest)]

def Request.lookup (keys : List (String × String)) : Request :=
  { route := .lookup, path := "/v1/lookup"
    body := some ⟨(FvapiSpec.Json.canonical
      (.object (keys.map fun (key, text) => (key, .str text)))).toArray⟩ }

def Request.entry (id : String) (revision : Option String) : Request :=
  { route := .entry, path := "/v1/entries/" ++ id ++ revision.elim "" ("?revision=" ++ ·) }

def Request.archive (name : String) : Request :=
  { route := .bundle, path := "/v1/bundles/" ++ name, most := 16777216 }

def Request.piece (name piece : String) : Request :=
  { route := .bundle, path := "/v1/bundles/" ++ name ++ "/pieces/" ++ piece, most := 4194304 }

/-- B2: what curl is told for a request. -/
def told (service : Service) (request : Request) : List (String × Option String) :=
  [("url", some (service.origin.text ++ request.path)),
    ("proto", some (if service.origin.secure then "=https" else "=http")), ("http1.1", none),
    ("noproxy", some "*")] ++
  (if service.origin.secure then [("tlsv1.2", none)] else []) ++
  (if service.origin.secure ∧ service.authority.isSome then
    [("cacert", some "ca.pem"), ("capath", some "none")] else []) ++
  [("header", some ("Authorization: Bearer " ++ service.key))] ++
  (if request.body.isSome then [("header", some "Content-Type: application/json"),
    ("header", some "Expect:"), ("data-binary", some "@body")] else []) ++
  [("user-agent", some ("fvapi/" ++ Fvapi.version)), ("connect-timeout", some "10"),
    ("max-time", some "900"), ("speed-limit", some "1024"), ("speed-time", some "30"),
    ("max-filesize", some (toString request.most)), ("output", some "-"),
    ("write-out", some "%{http_code}"), ("silent", none), ("show-error", none), ("globoff", none)]

/-! How curl reads a configuration (its `src/tool_parsecfg.c`). Its releases agree on this where the
text is `Clear`: a zero octet would join two lines, + they differ on what else counts as a blank. -/

def Clear (text : String) : Prop := ∀ c ∈ text.toList, c = '\n' ∨ 32 ≤ c.toNat ∧ c.toNat < 127

def blank (c : Char) : Bool := c = ' ' || c = '\t'

/-- Up to the next quote; a backslash gives the character behind it, before `t n r v` the usual one.
-/
def quoted : List Char → List Char
  | [] | ['\\'] | '"' :: _ => []
  | '\\' :: c :: rest => (if c = 't' then '\t' else if c = 'n' then '\n' else if c = 'r' then '\r'
      else if c = 'v' then '\x0b' else c) :: quoted rest
  | c :: rest => c :: quoted rest

/-- What stands behind the name: nothing, a value in quotes, or one up to a space. -/
def valued : List Char → Option String
  | [] => none
  | '"' :: rest => some (String.ofList (quoted rest))
  | rest => some (String.ofList (rest.takeWhile (!Char.isWhitespace ·)))

/-- What ends an option's name; behind a dash in front a blank alone does. -/
def ends (dash : Bool) (c : Char) : Bool := blank c || (!dash && (c = '=' || c = ':'))

/-- One line: nothing, or an option with its value, if it has one. -/
def option (line : List Char) : Option (String × Option String) :=
  let line := line.dropWhile blank
  let ends := ends (line.head? = some '-')
  if line = [] ∨ line.head? = some '#' then none else
  some (String.ofList (line.takeWhile (!ends ·)),
    valued ((line.dropWhile (!ends ·)).dropWhile ends))

def configuration (text : String) : List (String × Option String) :=
  (text.toList.splitOn '\n').filterMap option

/-- This run of curl is this request to this service. -/
structure Sends (service : Service) (request : Request) (run : Sent) : Prop where
  lines : ∃ text : String, run.lines = text.toUTF8 ∧ Clear text ∧
    configuration text = told service request
  body : run.body = request.body
  authority : run.authority = if service.origin.secure then service.authority else none
  most : run.most = request.most

/-- This service answered this request so: curl ended well, with the body + the status behind it;
what they mean = the wire's rule (`FvapiSelf.Wire.ResponseExact`). -/
def Answers (log : Log) (service : Service) (request : Request) (status : Nat)
    (response : Fvapi.Wire.Response) : Prop :=
  ∃ (runs : List Sent) (ends : List Ended) (place : Nat) (run : Sent) (ended : Ended)
      (body : Bytes), ⟨.send runs, ends⟩ ∈ log ∧ runs[place]? = some run ∧
      ends[place]? = some ended ∧
      Sends service request run ∧ ended.exit = 0 ∧ ended.more = false ∧
      ended.out.data.toList = body.data.toList ++ Bundle.words (toString status) ∧
      100 ≤ status ∧ status ≤ 599 ∧
      FvapiSpec.Wire.ResponseOutcome request.route status body (.ok response)

/-- The caller's own service did. -/
def Answered (log : Log) (request : Request) (status : Nat) (response : Fvapi.Wire.Response) :
    Prop := ∃ service, Set log service ∧ Answers log service request status response

/-! ## A bundle that is told of (E) -/

/-- The cache had this archive, or the service sent it + the cache got it; a whole bundle is in it.
-/
structure Brought (hash : Bytes → String) (log : Log) (archive : Bytes) (bundle : Bundle) :
    Prop where
  named : Sha256 (hash archive)
  came : ⟨.kept (hash archive), some archive⟩ ∈ log ∨
    Answered log (Request.archive (hash archive)) 200 (.bytes archive) ∧
      ⟨.keep (hash archive) archive, ()⟩ ∈ log
  whole : Bundle.Whole hash bundle
  text : archive.data.toList = Bundle.archive (Bundle.content bundle)

/-- Where the cache of this run keeps an object of this name. -/
def Lies (log : Log) (name path : String) : Prop :=
  ∃ cache first rest, ⟨.start cache, .ok ()⟩ ∈ log ∧ name = first ++ rest ∧ first.length = 2 ∧
    path = cache ++ "/objects/" ++ first ++ "/" ++ rest

/-- The entry has this key: its subject has it, or for the other two kinds one of its targets. -/
def Has (entry : Value) (key text : String) : Prop :=
  if key = "artifact_sha256" then (entry.get? "subject").bind (·.get? key) = some (.str text)
  else ∃ targets, entry.get? "targets" = some (.arr targets) ∧
    ∃ target ∈ targets, target.get? key = some (.str text)

/-- E1: a hit = the service's answer to these keys, the bundle that it speaks of, which has them;
the entry as the bundle's manifest has it, where its archive lies. -/
structure Found (hash : Bytes → String) (log : Log) (said : Options) (answer entry : Value)
    (path : String) (archive : Bytes) (bundle : Bundle) : Prop where
  answered : ∃ keys, Keys log said keys ∧ Answered log (Request.lookup keys) 200 (.json answer) ∧
    ∀ key ∈ keys, Has bundle.manifest.entry key.1 key.2
  brought : Brought hash log archive bundle
  id : answer.get? "entry" = bundle.manifest.entry.get? "id"
  revision : answer.get? "revision" = bundle.manifest.entry.get? "revision"
  refers : Bundle.Refers hash archive bundle answer
  entry : entry = bundle.manifest.entry
  path : Lies log (hash archive) path

/-- E2: the service's answer for this entry, in the revision that was asked for, if one was. -/
def Shown (log : Log) (said : Options) (id : String) (answer : Value) : Prop :=
  Answered log (Request.entry id (said.lookup "--revision")) 200 (.json answer) ∧
    answer.get? "id" = some (.str id) ∧
    ∀ text, said.lookup "--revision" = some text → ∃ number : Nat, text = toString number ∧
      answer.get? "revision" = some (.int number)

/-- E2: the archive of this name, or the one that belongs to the entry; its files stand in the
folder. -/
structure Fetched (hash : Bytes → String) (log : Log) (said : Options) (what : String)
    (archive : Bytes) (bundle : Bundle) (folder : String) : Prop where
  asked : Sha256 what ∧ hash archive = what ∧ said.lookup "--revision" = none ∨
    ¬ Sha256 what ∧ ∃ answer, Shown log said what answer ∧
      (∀ name ∈ Bundle.own, answer.get? name = bundle.manifest.entry.get? name) ∧
      Bundle.Refers hash archive bundle answer
  brought : Brought hash log archive bundle
  named : said.lookup "-o" = some folder
  new : ⟨.text folder, .missing⟩ ∈ log
  unpacked : ⟨.unpack (Bundle.content bundle) folder, .ok ()⟩ ∈ log

/-- A miss is the service's too, member by member; nothing of its `detail` where that holds the key.
-/
def Missed (log : Log) (said : Options) (answer : Value) : Prop :=
  ∃ service keys own detail, Set log service ∧ Keys log said keys ∧
    Answers log service (Request.lookup keys) 404 (.json own) ∧
    own.get? "error" = some (.str "miss") ∧ own.get? "detail" = some (.str detail) ∧
    ∀ name, answer.get? name = if name ≠ "detail" then own.get? name else
      some (.str (if (detail.splitOn service.key).length = 1 then detail else ""))

/-- What is told of a hit, judged where he brings a statement of his own; of an unpacked bundle; of
a miss. -/
def Right (hash : Bytes → String) (args : List String) (log : Log) : Told → Prop
  | .found answer entry path judged => ∃ said archive bundle, Line args "lookup" said [] ∧
      Found hash log said answer entry path archive bundle ∧
      judged.isSome = (said.lookup "--challenge").isSome
  | .fetched entry value path folder => ∃ said what archive bundle, Line args "fetch" said [what] ∧
      Fetched hash log said what archive bundle folder ∧ entry = bundle.manifest.entry ∧
      Lies log (hash archive) path ∧ Bundle.Refers hash archive bundle (.obj [("bundle", value)])
  | .missed answer => ∃ said, Line args "lookup" said [] ∧ Missed log said answer
  | _ => True

/-- The files of the folder that `verify` names, as they are, make this archive. -/
def Folded (args : List String) (log : Log) (said : Options) (archive : Bytes) : Prop :=
  ∃ folder text listed files, Line args "verify" said [folder] ∧
    ⟨.manifest folder, .bytes text⟩ ∈ log ∧ ⟨.files folder listed, .ok files⟩ ∈ log ∧
    archive.data.toList = Bundle.archive (⟨"manifest.json", text⟩ :: files)

/-! ## What the checkers say (D6, D9) -/

/-- The comparator's yes (U2 P3). -/
def Accepts (ran : Ran) : Prop := ran.exit = some 0 ∧ ran.late = false

/-- Its no to a proof that rests on an axiom which is not permitted. -/
def Refuses (ran : Ran) : Prop :=
  (∃ code, ran.exit = some code ∧ 0 < code ∧ code < 128) ∧ ran.late = false ∧
    1 < (ran.stderr.splitOn "Illegal axiom detected:").length

/-- What the comparator is told of one theorem: its name, the axioms that its proof may rest on. -/
def comparing (name : String) (permitted : List String) : Bytes :=
  ⟨(FvapiSpec.Json.canonical (.object [("challenge_module", .str "Challenge"),
    ("solution_module", .str "Solution"), ("theorem_names", .arr [.str name]),
    ("definition_names", .arr []),
    ("permitted_axioms", .arr (permitted.map .str))]) ++ [10]).toArray⟩

/-- This attempt = a run of this kernel of the profile that ended by itself, with this code. (`env`
ends with 126 or 127 where it could not start the kernel, unless the profile knows the code as the
kernel's.) -/
structure RunOf (profile : Profile) (attempt : FvaRecheck.Attempt) (spec : KernelSpec)
    (seen : FvaRecheck.Observation) (code : Nat) : Prop where
  kernel : spec ∈ profile.kernels ∧ spec.id.name = attempt.kernel
  ended : attempt.origin = .run seen ∧ seen.end = .exited code
  started : code = 126 ∨ code = 127 → spec.statusMap.lookup code ≠ none

/-- What such a run says by the profile's rules for its kernel: a yes, or what the kernel lacks.
(For a pass nothing else counts.) -/
inductive Says (spec : KernelSpec) (seen : FvaRecheck.Observation) (code : Nat) :
    KernelStatus → Prop
  | accept : code ≤ 128 → spec.statusMap.lookup code = some .accept → Says spec seen code .accept
  /-- Nothing tells of a crash; the profile's pattern is found, + in the first line of the whole
  standard error it finds the feature. -/
  | decline {pattern text feature : String} : code ≤ 128 →
      spec.statusMap.lookup code = some .decline →
      (∀ crash ∈ spec.crashPatterns, ∀ stream ∈ [seen.err.stream, seen.out.stream],
        FvaRecheck.Regex.searchBytes crash stream.bytes = none) →
      spec.declinePattern = some pattern → seen.err.stream.complete = true →
      FvaRecheck.Regex.searchBytes pattern seen.err.stream.bytes ≠ none →
      String.fromUTF8? ⟨seen.err.stream.bytes.toArray⟩ = some text →
      FvaRecheck.Regex.search pattern ((text.splitOn "\n").headD "") = some feature →
      Says spec seen code (.decline feature)

/-- The kernels' runs on the export, one by one what `runs` says of them. -/
def Tell (profile : Profile) (attempts : List FvaRecheck.Attempt) (runs : List KernelResult) :
    Prop :=
  attempts.length = runs.length ∧ ∀ pair ∈ attempts.zip runs, ∃ spec seen code,
    RunOf profile pair.1 spec seen code ∧ spec.id = pair.2.kernel ∧
      Says spec seen code pair.2.status

/-- Each kernel's run on a false theorem: none took it for proved. -/
def Refute (profile : Profile) (attempts : List FvaRecheck.Attempt) : Prop :=
  (attempts.map (·.kernel)).Perm (profile.kernels.map (·.id.name)) ∧
    ∀ attempt ∈ attempts, ∃ spec seen code,
      RunOf profile attempt spec seen code ∧ ¬ Says spec seen code .accept

/-- What the checkers said amounts to a yes. -/
structure Convinces (profile : Profile) (checks : Checks) (runs : List KernelResult) : Prop where
  /-- Yes to the theorem, no to a false one. -/
  comparator : Accepts checks.comparator ∧ Refuses checks.canary
  kernels : ∃ attempts pass covered missing,
    checks.kernels = .checked attempts pass covered missing ∧
      Tell profile (attempts.filter (·.phase = .proof)) runs ∧
      Refute profile (attempts.filter (·.phase ≠ .proof))
  /-- One of each kernel of the profile, no other; P1 passes them. -/
  once : (runs.map (·.kernel)).Perm (profile.kernels.map (·.id))
  policy : FvapiSpec.Policy.Pass runs

/-! ## A pass (D) -/

/-- All that a `pass` speaks of. -/
structure Case where
  file : String
  release : String
  stated : Stated
  archive : Bytes
  bundle : Bundle
  /-- The target that is proved: its place in the entry, its name. -/
  place : Nat
  name : String
  /-- X. -/
  each : Export
  profile : Profile
  wanted : Wanted
  made : Made
  /-- SHA-256 + size of the export that was judged. -/
  whole : String × Nat
  sums : Sums
  order : Order
  checks : Checks
  time : Nat

/-- Where the bundle is from: the files of the folder that `verify` names, as they are; or the very
hit that is told with the judgement. -/
def Case.From (hash : Bytes → String) (args : List String) (log : Log) (told : Told)
    (said : Options) (case : Case) : Prop :=
  match told with
  | .verdict _ => Folded args log said case.archive
  | .found answer entry path _ => Line args "lookup" said [] ∧
      Found hash log said answer entry path case.archive case.bundle
  | _ => False

/-- D5: what puts the export in its place + tells its sum: X's pieces one behind the other, or the
caller's own file. -/
def Case.laid (said : Options) (case : Case) : Exchange :=
  match said.lookup "--export" with
  | none => ⟨.join case.each.pieces, some case.whole⟩
  | some path => ⟨.borrow path, .ok case.whole⟩

/-- What was done before nothing was found against it. -/
structure Case.Stands (hash : Bytes → String) (log : Log) (said : Options) (case : Case)
    (runs : List KernelResult) : Prop where
  /-- D2: the statement in the caller's file, by the name that he gives, as the one Lean
  installation reads it that all the rest runs on. -/
  statement : said.lookup "--challenge" = some case.file ∧
    ⟨.state case.file (said.lookup "--theorem") case.release, .ok case.stated⟩ ∈ log
  release : Installed log case.release
  bundle : Bundle.Whole hash case.bundle
  text : case.archive.data.toList = Bundle.archive (Bundle.content case.bundle)
  /-- The entry's first target with the statement's digest. -/
  target : let digests := (Bundle.targets case.bundle.manifest.entry).map (·[1]?)
    (∃ spec module, (Bundle.targets case.bundle.manifest.entry)[case.place]? =
      some [spec, case.stated.digest, module, case.name]) ∧
    ∀ earlier < case.place, digests[earlier]? ≠ some (some case.stated.digest)
  each : ∃ proof, case.bundle.manifest.proofs[case.place]? = some proof ∧
    case.bundle.manifest.exports[proof.place]? = some case.each
  profile : Chosen hash log said case.profile ∧
    FvapiSpec.Profile.RunSetOk .caller (case.profile.kernels.map (·.id))
  /-- What the helper is told: this theorem, X's axioms, the caller's, the profile's targets, the
  paths of the bundle. -/
  wanted : case.wanted.name = case.name ∧ Permitted said case.wanted.permitted ∧
    case.wanted.axioms = (if (said.lookup "--export").isSome then none else some case.each.axioms) ∧
    case.wanted.targets = case.profile.comparatorTargets ∧
    case.wanted.paths = case.bundle.manifest.files.map (·.path)
  /-- D3, D4: a challenge for this theorem, whose name is the same one for the comparator, which
  reads it with `String.toName`; it permits no axiom that the caller does not. -/
  made : case.made.name = case.name ∧
    Lean.Syntax.decodeNameLit ("`" ++ case.name) = some case.name.toName ∧
    ∀ text ∈ case.made.permitted, text ∈ case.wanted.permitted
  /-- D5: X by its SHA-256 + size, where it is not the caller's own file. -/
  whole : said.lookup "--export" = none → case.whole = (case.each.sha256, case.each.bytes)
  /-- The run's last steps. D5: the export is in its place. D3, D7: the challenge is made + the host
  is as the profile has it. D6: the files, the checkers, the files again: nothing has changed. -/
  last : ∃ before ready, log = before ++ [case.laid said,
      ⟨.ready case.wanted case.profile case.release, ready⟩, ⟨.sums, case.sums⟩,
      ⟨.check case.order, case.checks⟩, ⟨.sums, case.sums⟩, ⟨.now, case.time⟩] ∧
    ready.problems = [] ∧ ready.causes = [] ∧ ready.made = .ok case.made
  sums : case.sums.whole = some case.whole ∧ case.sums.challenge.isSome ∧ case.sums.canary.isSome ∧
    case.sums.orders = (some (comparing case.name case.made.permitted),
      some (comparing case.made.canary case.made.permitted))
  /-- nanoda, which refuses an export that so much as declares another axiom, is told of these too,
  each as it stands or without `«»`, + of `propext`, which every export declares. -/
  order : case.order.profile = case.profile ∧ case.order.release = case.release ∧
    case.order.sha256 = case.whole.1 ∧ ∀ text ∈ case.order.axioms, text = "propext" ∨
      ∃ one ∈ case.made.permitted, text = one ∨ ∃ name : Lean.Name,
        Lean.Syntax.decodeNameLit ("`" ++ one) = some name ∧ text = name.toString (escape := false)
  /-- The kernels' one copy of the export was this one to the end. -/
  copy : case.checks.copy = some case.whole
  checkers : Convinces case.profile case.checks runs

/-- The report names these very things. -/
structure Case.Report (hash : Bytes → String) (said : Options) (judged : Judged) (case : Case) :
    Prop where
  statement : judged.statement = some case.stated
  name : judged.name = some case.name
  permitted : judged.permitted = case.made.permitted
  modules : judged.modules = case.made.modules
  whole : judged.whole = some case.whole
  borrowed : judged.borrowed = (said.lookup "--export").isSome
  challenge : judged.challenge = case.sums.challenge.map Prod.fst
  profile : judged.profile = some (case.profile.id, "sha256:" ++ case.profile.comparator.sha256)
  time : judged.atMs = case.time
  /-- What the bundle says of itself: the entry, this target, the axioms of its proof. -/
  said : ∃ targets target proof,
    case.bundle.manifest.entry.get? "targets" = some (.arr targets) ∧
    targets[case.place]? = some target ∧ case.bundle.manifest.proofs[case.place]? = some proof ∧
    judged.said = some {
      bundle := hash case.archive
      id := (case.bundle.manifest.entry.get? "id").getD .null
      revision := (case.bundle.manifest.entry.get? "revision").getD .null
      target := some target
      axioms := proof.axioms }

/-- The judgement that a report holds: `verify`'s, or one behind a hit. -/
def judgement : Told → Option Judged
  | .verdict judged | .found _ _ _ (some judged) => some judged
  | _ => none

/-! ## What the world is asked for -/

/-- A file that a run reads: the profile or the new folder of the command line, a setting. -/
def Looks (args : List String) (log : Log) (path : String) : Prop :=
  (∃ command said others, Line args command said others ∧
    (said.lookup "--profile" = some path ∨ said.lookup "-o" = some path)) ∨
  ∃ variables, ⟨.environment, variables⟩ ∈ log ∧
    ((variables.lookup "FVAPI_URL" = none ∧ place variables "FVAPI_URL" "url" = some path) ∨
      ∃ setting ∈ [("FVAPI_KEY_FILE", "key"), ("FVAPI_CA", "ca.pem"),
        ("FVAPI_PROFILE", "profile.json")], place variables setting.1 setting.2 = some path)

/-- Each request that this command line + the log so far give reason for. -/
inductive Proper (hash : Bytes → String) (args : List String) (before : Log) : Request → Prop
  | lookup {said : Options} {keys : List (String × String)} : Line args "lookup" said [] →
      Keys before said keys → keys ≠ [] → Proper hash args before (Request.lookup keys)
  | entry {said : Options} {id : String} : Line args "fetch" said [id] → ¬ Sha256 id →
      FvapiSpec.Wire.ScalarDenotes .ident (.str id) →
      (∀ text, said.lookup "--revision" = some text → ∃ number : Nat, text = toString number) →
      Proper hash args before (Request.entry id (said.lookup "--revision"))
  /-- The archive that he names, or one that an answer to him speaks of. -/
  | archive {name : String} : Sha256 name →
      ((∃ said, Line args "fetch" said [name]) ∨ ∃ request answer,
        Answered before request 200 (.json answer) ∧
          (answer.get? "bundle").bind (·.get? "sha256") = some (.str name)) →
      Proper hash args before (Request.archive name)
  /-- A piece of an export of the bundle that is there: it was sent, or he has its files. -/
  | piece {archive : Bytes} {bundle : Bundle} {each : Export} {piece : String} :
      Bundle.Whole hash bundle → archive.data.toList = Bundle.archive (Bundle.content bundle) →
      (Brought hash before archive bundle ∨ ∃ said, Folded args before said archive) →
      each ∈ bundle.manifest.exports → piece ∈ each.pieces →
      Proper hash args before (Request.piece (hash archive) piece)

/-- What the log so far gives a right to ask for: his variables, once; folders + files that the
caller names, each for what he names it; objects of the cache by a SHA-256 alone, none kept under
another name than its own; no path that leaves its folder; of the service the requests above, none
where he brings an export of his own; programs of the profile + the installation that are his. -/
def Allowed (hash : Bytes → String) (args : List String) (before : Log) : Ask → Prop
  | .environment => ∀ variables, ⟨.environment, variables⟩ ∉ before
  | .wait _ | .sums | .now => True
  | .text path => Looks args before path
  | .release asked => ∃ variables, ⟨.environment, variables⟩ ∈ before ∧
      variables.lookup "FVAPI_LEAN_SYSROOT" = asked
  | .start cache => ∃ variables, ⟨.environment, variables⟩ ∈ before ∧
      (variables.lookup "FVAPI_CACHE" <|> folder variables "XDG_CACHE_HOME" "/.cache/fvapi") =
        some cache
  | .send runs => (∃ command said others, Line args command said others ∧
        said.lookup "--export" = none) ∧
      ∀ run ∈ runs, ∃ service request, Set before service ∧ Proper hash args before request ∧
        Sends service request run
  | .kept name | .forget name => Sha256 name
  | .keep name object => Sha256 name ∧ hash object = name
  | .join names => ∀ name ∈ names, Sha256 name
  | .manifest folder => ∃ said, Line args "verify" said [folder]
  | .files folder listed => (∃ said, Line args "verify" said [folder]) ∧
      ∀ file ∈ listed, Bundle.Path file.path
  | .unpack content folder => (∃ said what, Line args "fetch" said [what] ∧
      said.lookup "-o" = some folder) ∧ Bundle.Proper content ∧ ⟨.text folder, .missing⟩ ∈ before
  | .state file name release => Installed before release ∧ ∃ command said others,
      Line args command said others ∧ said.lookup "--challenge" = some file ∧
        said.lookup "--theorem" = name
  | .borrow file => ∃ said others, Line args "verify" said others ∧
      said.lookup "--export" = some file
  | .ready _ profile release => Installed before release ∧ ∃ command said others,
      Line args command said others ∧ Chosen hash before said profile
  | .check order => Installed before order.release ∧ ∃ command said others,
      Line args command said others ∧ Chosen hash before said order.profile

/-! ## The verdict + the exit code (D9, F2) -/

/-- U2 P3: the facts of a re-check amount to a pass. -/
structure Amounts (expected : List Fvapi.Verify.KernelId) (facts : Fvapi.Verify.Replay.Facts)
    (runs : List KernelResult) : Prop where
  setup : facts.setupCauses = []
  snapshot : facts.snapshotOk = true
  exports : facts.exportsOk = true
  comparator : facts.comparatorCause = none
  once : (runs.map (·.kernel)).Nodup ∧ ∀ kernel, kernel ∈ runs.map (·.kernel) ↔ kernel ∈ expected
  policy : FvapiSpec.Policy.Pass runs

/-- F2. -/
def exit : Told → UInt32
  | .found _ _ _ none | .fetched .. => 0
  | .found _ _ _ (some judged) | .verdict judged => if judged.causes = [] then 0 else 1
  | .usage _ | .taken _ | .unstated .moduleFile _ | .unstated .incompleteEnvironment _ => 2
  | .unstated (.digest cause) _ => (DigestAnswer.table cause).2.2
  | .missed _ => 3
  | .refused .. | .unreachable _ | .badResponse _ => 5
  | .unsupported _ => 6

/-! ## The record of a judgement (F1) -/

/-- Those of the members that have a value. -/
def present (members : List (String × Option Value)) : List (String × Value) :=
  members.filterMap fun (name, value) => value.map fun value => (name, value)

def texts (items : List String) : Value := .arr (items.map .str)

/-- A kernel's run, a yes or not. -/
def kernel (run : KernelResult) : Value :=
  let family := match run.kernel with
    | .leanchecker | .leancheckerParanoid | .lean4lean => "lean"
    | .nanoda => "nanoda"
    | .conLeche | .conRon => "con"
  let (status, feature) : String × Option String := match run.status with
    | .accept => ("accept", none)
    | .reject => ("reject", none)
    | .decline feature => ("decline", some feature)
    | .crash => ("crash", none)
    | .timeout => ("timeout", none)
  .object (present [("name", some (.str run.kernel.name)), ("lineage", some (.str family)),
    ("status", some (.str status)), ("feature", feature.map .str)])

/-- The kernels that said yes, each once. -/
def accepted (runs : List KernelResult) : List String :=
  ((runs.map (·.kernel)).eraseDups.filter fun kernel =>
    runs.any fun run => run.kernel = kernel ∧ run.status = .accept).map (·.name)

/-- The caller's statement, + the bundle's modules that it may speak of. -/
def statement (judged : Judged) : Option Value :=
  judged.statement.map fun one => .object [("declaration", .str one.declaration),
    ("statement_digest", .str one.digest), ("imports", texts one.imports),
    ("package_modules", texts judged.modules)]

/-- What the bundle says of itself. -/
def manifest (one : Said) : Value :=
  .object (present [("bundle_sha256", some (.str one.bundle)),
    ("entry", some (.object [("id", one.id), ("revision", one.revision)])), ("target", one.target)])

/-- What was checked, only behind a pass. -/
def receipt (build : String) (judged : Judged) : Option Value :=
  match judged.causes, judged.whole, judged.challenge, judged.profile with
  | [], some (sha256, _), some challenge, some (profile, comparator) =>
    some (.object (present [("build", some (.str build)),
      ("verification_profile", some (.str profile)), ("comparator", some (.str comparator)),
      ("kernels", some (.arr (judged.kernels.map kernel))),
      ("at_ms", some (.int judged.atMs)), ("challenge_sha256", some (.str challenge)),
      ("export_sha256", some (.str sha256)),
      ("export_from", some (.str (if judged.borrowed then "file" else "bundle"))),
      ("permitted_axioms", some (texts judged.permitted)), ("theorem", judged.name.map .str),
      ("statement", statement judged), ("manifest", judged.said.map manifest)]))
  | _, _, _, _ => none

def record (build : String) (judged : Judged) : List (String × Option Value) := [
  ("verdict", some (.str (if judged.causes = [] then "pass" else "fail"))),
  ("causes", some (texts judged.causes)), ("diagnostics", some (texts judged.diagnostics)),
  ("statement", statement judged), ("theorem", judged.name.map .str),
  ("axioms", judged.said.map fun one => .object
    [("permitted", texts judged.permitted), ("bundle", texts one.axioms)]),
  ("export", judged.whole.map fun (sha256, bytes) => .object [("sha256", .str sha256),
    ("bytes", .int bytes), ("from", .str (if judged.borrowed then "file" else "bundle"))]),
  ("kernels", if judged.kernels = [] then none else some (.arr (judged.kernels.map kernel))),
  ("accepted_by", if judged.kernels = [] then none else some (texts (accepted judged.kernels))),
  ("manifest", judged.said.map manifest), ("receipt", receipt build judged)]

/-- These members, no other one. -/
def Recorded (build : String) (value : Value) (judged : Judged) : Prop :=
  value = .object (present (record build judged))

/-- Where the record of a judgement stands: `verify` prints nothing else, behind a hit it is one
member, none where nothing was judged. -/
def Records (build : String) (value : Value) : Told → Prop
  | .verdict judged => Recorded build value judged
  | .found _ _ _ (some judged) => ∃ record, value.get? "verification" = some record ∧
      Recorded build record judged
  | .found _ _ _ none => value.get? "verification" = none
  | _ => True

end FvapiSpec.Client

