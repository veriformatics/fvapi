import Fvapi.Version
import Fvapi.Check.Worker
import Fvapi.Client.Hands
import Fvapi.Client.Report
import Fvapi.Dev
import Fvapi.DigestAnswer
import Fvapi.Code.Report
import Fvapi.Serve.Admin
import Fvapi.Serve.Life

namespace Fvapi.Cli

open Fvapi.DigestAnswer (Answer Cause detail)

inductive Stream where
  | stdout
  | stderr
  deriving DecidableEq, Repr

/-- What one invocation prints and returns; `run` performs it, tests inspect it. -/
structure Reply where
  stream : Stream
  text : String
  code : UInt32
  deriving DecidableEq, Repr

def usage : String :=
  "usage: fvapi <command>\n\n" ++
  "commands:\n" ++
  "  --version                Print the version.\n" ++
  "  help                     Print this help.\n" ++
  "  lookup [--spec ID] [--sha256 HASH] [--digest KEY] [--challenge FILE [--theorem NAME]\n" ++
  "         [--axioms A,B,C] [--profile FILE]]\n" ++
  "                           Ask the service for a proof about these keys. With --challenge\n" ++
  "                           ask for the statement in FILE, and check what comes back.\n" ++
  "  fetch ID|HASH [--revision N] -o DIR\n" ++
  "                           Get the files of an entry into a new directory.\n" ++
  "  verify DIR --challenge FILE [--theorem NAME] [--axioms A,B,C] [--export FILE]\n" ++
  "         [--profile FILE]\n" ++
  "                           Check on this machine that DIR proves the statement in FILE.\n" ++
  "                           The proof may use the axioms A, B and C alone. Without --axioms\n" ++
  "                           these are propext, Classical.choice and Quot.sound.\n" ++
  "  check ID INPUT --spec ID --revision N [--verify [--axioms A,B,C] [--profile FILE]]\n" ++
  "         [--require-certificate]\n" ++
  "                           Ask the checker of an entry about the bytes of the file INPUT.\n" ++
  "                           With --verify check on this machine that the certificate behind\n" ++
  "                           the answer proves it. With --require-certificate an answer\n" ++
  "                           without a certificate is a failure.\n" ++
  "  digest FILE [THEOREM]    Print the lookup key of a statement in a Lean file.\n" ++
  "  fingerprint FILE [FUNCTION]...\n" ++
  "                           Print a fingerprint of the code of each function in a\n" ++
  "                           WebAssembly file. FUNCTION is an exported name, or # and\n" ++
  "                           an index.\n" ++
  "  serve --state DIR [--listen 127.0.0.1:PORT] [--events FILE] [--ready-file FILE]\n" ++
  "         [--certificate-seconds N]\n" ++
  "                           Run the service on this machine, for a proxy in front of it.\n" ++
  "                           Without a port it takes a free one. A certificate may take\n" ++
  "                           N seconds, 60 without it, 120 at most. With 0 none is made.\n" ++
  "  admin init --state DIR [--output FILE]\n" ++
  "                           Make the state of a service. Print the key of its caller, or\n" ++
  "                           write it to a new FILE.\n" ++
  "  admin key replace --state DIR [--output FILE]\n" ++
  "                           Make a new key. The old one ends at once.\n\n" ++
  "fvapi --json <command>: standard output holds exactly one JSON object, failures included.\n"

/-- Exit codes follow `docs/api.md`: 0 success, 2 usage. -/
def dispatch : List String → Reply
  | ["--version"] => ⟨.stdout, s!"fvapi {version}\n", 0⟩
  | ["help"] | ["--help"] => ⟨.stdout, usage, 0⟩
  | _ => ⟨.stderr, usage, 2⟩

/-- `dispatch` for `--json`: the object + the same exit code. -/
def dispatchJson : List String → Json.Value × UInt32
  | ["--version"] => (.object [("version", .str version)], 0)
  | ["help"] | ["--help"] => (.object [("usage", .str usage)], 0)
  | args =>
    let why := if args.isEmpty then "no command" else s!"no such command: {" ".intercalate args}"
    (.object [("detail", .str (detail why)), ("error", .str "usage")], 2)

/-- Bytes on standard output, delivered or an error: an unflushed buffer would be lost silently. -/
def put (bytes : ByteArray) : IO Unit := do
  let out ← IO.getStdout
  out.write bytes
  out.flush

/-- All of `source` where it has at most `cap` bytes. The rest of a longer one is read and
dropped, so its writer never blocks. -/
def readAtMost (cap : Nat) (source : IO.FS.Handle) : IO (Option ByteArray) := do
  let mut kept : Option ByteArray := some .empty
  repeat
    let chunk ← source.read 65536
    if chunk.isEmpty then break
    kept := kept.bind fun k => if k.size + chunk.size ≤ cap then some (k ++ chunk) else none
  return kept

/-- The answer of the helper beside this executable, the one shipped program that links Lean's
elaborator (`docs/contracts/U5-lookup.md` D8). It runs the caller's file: it gets no standard
input, and its standard output counts only as one whole record (a detail of 4,096 bytes takes at
most twice as many in JSON). -/
def askHelper (args : List String) : IO Answer := do
  let helper := ((← IO.appPath).parent.getD ".") / "fvapi-digest"
  unless ← helper.pathExists do
    return .failure .internal (detail s!"{helper} is missing")
  let child ← IO.Process.spawn
    { cmd := helper.toString, args := args.toArray, stdin := .null, stdout := .piped }
  let bytes ← readAtMost 16384 child.stdout
  let exit ← child.wait
  match bytes.bind (DigestAnswer.read · exit) with
  | some answer => return answer
  | none => return .failure .internal (detail (s!"the helper ended with status {exit} and no " ++
      "valid answer: code in the file may have written to standard output"))

/-- `fvapi digest`. A failure starts on a line of its own: code in the file may have left one
unfinished on standard error. -/
def digest (json : Bool) (args : List String) : IO UInt32 := do
  let answer ← match args.find? DigestAnswer.reserved.contains with
    | some word => pure (.failure .usage (detail (DigestAnswer.unknownOption word)))
    | none => try askHelper args catch e => pure (.failure .internal (detail (toString e)))
  match json, answer with
  | true, _ => put answer.print
  | false, .digest text => put (text ++ "\n").toUTF8
  | false, .failure cause why =>
    let start := if cause = .usage then "" else "\n"
    IO.eprintln s!"{start}fvapi: digest: {cause.text}: {why}"
  return answer.exit

/-- `fvapi lookup | fetch | verify | check` (`docs/contracts/U9-client.md` F, `U10-check.md` G). -/
def client (json : Bool) (args : List String) : IO UInt32 := do
  let told ← Client.Hands.run args
  if json then put ((Json.print (Client.Report.value s!"fvapi/{version}" told)).push 10)
  else
    let (answer, why) := Client.Report.plain told
    put answer.toUTF8
    unless why.isEmpty do IO.eprintln s!"fvapi: {args.headD ""}: {detail why}"
  return told.exit

/-- `fvapi fingerprint`: what it prints, its exit status. -/
def fingerprint (json : Bool) (args : List String) : IO UInt32 := do
  let fail (why : Code.Failure) (text : String) : IO UInt32 := do
    if json then
      put ((Json.print (.object [("cause", .str why.text), ("detail", .str (detail text)),
        ("error", .str why.code)])).push 10)
    else IO.eprintln s!"fvapi: fingerprint: {why.text}: {detail text}"
    return why.exit
  let path :: asked := args | fail .usage "no file"
  if path.startsWith "-" then return ← fail .usage s!"no such option: {path}"
  let .ok file ← (IO.FS.readBinFile path).toBaseIO | fail .unreadableFile s!"cannot read {path}"
  match Code.Source.read file with
  | .error cause => fail (.file cause) cause.detail
  | .ok source =>
    match source.rows asked with
    | .error one => fail .missingFunction s!"the file defines no such function: {one}"
    | .ok rows =>
      if json then
        put ((Json.print (Code.reportValue (Hash.hex (Hash.sha256 file)) source rows)).push 10)
      else put (String.join (rows.map Code.Row.line)).toUTF8
      return Code.status asked rows

/-- `fvapi serve`. -/
def serve (args : List String) : IO UInt32 := do
  Check.Worker.undumped
  match args with
  -- Its own processes (`docs/contracts/U10-check.md` D5).
  | ["--worker", state] => Check.Worker.run state
  | ["--certify", state, folder] => Check.Worker.certify state folder
  | _ => match Serve.Options.read args with
    | some options => Serve.serve options
    | none =>
      IO.eprint usage
      return 2

/-- An IO error of the CLI itself ends with 5: an uncaught one would end with 1, which means a
failed verification (`docs/api.md` § CLI). -/
def orInternal (act : IO UInt32) : IO UInt32 := do
  match ← act.toBaseIO with
  | .ok code => return code
  | .error e =>
    discard (IO.eprintln s!"fvapi: internal: {detail (toString e)}").toBaseIO
    return 5

def run (args : List String) : IO UInt32 :=
  match args with
  | "dev" :: rest => Fvapi.Dev.run rest
  | "lookup" :: _ | "fetch" :: _ | "verify" :: _ | "check" :: _ => orInternal (client false args)
  | "--json" :: "lookup" :: _ | "--json" :: "fetch" :: _ | "--json" :: "verify" :: _
  | "--json" :: "check" :: _ => orInternal (client true args.tail)
  | "digest" :: rest => orInternal (digest false rest)
  | "--json" :: "digest" :: rest => orInternal (digest true rest)
  | "fingerprint" :: rest => orInternal (fingerprint false rest)
  | "--json" :: "fingerprint" :: rest => orInternal (fingerprint true rest)
  | "serve" :: rest => orInternal (serve rest)
  | "admin" :: rest => orInternal (Serve.Admin.run false rest)
  | "--json" :: "admin" :: rest => orInternal (Serve.Admin.run true rest)
  | "--json" :: rest => orInternal do
    let (answer, code) := dispatchJson rest
    put ((Json.print answer).push 10)
    return code
  | _ => orInternal do
    let r := dispatch args
    match r.stream with
    | .stdout => put r.text.toUTF8
    | .stderr => IO.eprint r.text
    return r.code

end Fvapi.Cli
