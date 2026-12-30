import Fvapi.Client.Command
import Fvapi.Client.Types
import Fvapi.Json

/-! What the caller has set up (contract U9 A). -/
namespace Fvapi.Client

open Fvapi.Bundle (Bytes)
open Fvapi.Verify (Profile Scope checkProfile)

/-- A server: its address without a path, whether it speaks TLS. -/
structure Origin where
  text : String
  secure : Bool
  deriving Repr, DecidableEq

namespace Origin

def hexadecimal (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- An address in brackets, or a name. -/
def hostFine : List Char → Bool
  | '[' :: rest =>
    let inner := rest.dropLast
    rest.getLast? == some ']' && 2 ≤ inner.length && inner.length ≤ 45 &&
      inner.all fun c => hexadecimal c || c == ':' || c == '.'
  | host => 1 ≤ host.length && host.length ≤ 253 &&
      host.all fun c => c.isAlphanum || c == '.' || c == '-'

/-- The host + what stands behind it. -/
def splitHost (text : List Char) : List Char × List Char :=
  match text with
  | '[' :: _ => (text.takeWhile (· != ']') ++ (text.dropWhile (· != ']')).take 1,
      (text.dropWhile (· != ']')).drop 1)
  | _ => (text.takeWhile (· != ':'), text.dropWhile (· != ':'))

def portFine : List Char → Bool
  | [] => true
  | ':' :: digits => (Command.number (String.ofList digits) 65535).isSome
  | _ => false

def read (text : String) : Option Origin :=
  let chars := text.toList
  let chars := if chars.getLast? == some '/' then chars.dropLast else chars
  let secure := "https://".toList.isPrefixOf chars
  let rest := chars.drop (if secure then 8 else 7)
  let (host, port) := splitHost rest
  let loopback := host == "127.0.0.1".toList || host == "[::1]".toList
  if hostFine host && portFine port &&
      (secure || ("http://".toList.isPrefixOf chars && loopback)) then
    some ⟨String.ofList chars, secure⟩
  else none

end Origin

/-- `U7-server.md` A1. -/
def keyFine (text : String) : Bool :=
  let hex (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f')
  let chars := text.toList
  chars.length == 83 && chars.take 6 == "fvapi_".toList && ((chars.drop 6).take 12).all hex &&
    (chars.drop 18).take 1 == ['_'] && (chars.drop 19).all hex

/-- Where to ask + as whom. -/
structure Service where
  origin : Origin
  key : String
  /-- The certificates that the server's must lead to, instead of the system's. -/
  authority : Option Bytes

structure Settings where
  /-- Or why there is none: what is not set matters once it is needed. -/
  service : Except String Service
  profile : Profile
  cache : String
  /-- The Lean installation that he names. -/
  release : Option String
  jobs : Option Nat

namespace Settings

abbrev Variables := List (String × String)

/-- `$XDG_…` where it is an absolute path, else below `$HOME`. -/
def below (variables : Variables) (base inHome : String) : Option String :=
  match variables.lookup base with
  | some path => if path.startsWith "/" then some (path ++ "/fvapi") else home
  | none => home
where home := (variables.lookup "HOME").map (· ++ inHome)

/-- What a variable is set to, behind its name. -/
def ofVariable (variables : Variables) (name : String) : Option (String × String) :=
  (variables.lookup name).map fun value => (name, value)

/-- A file that an option or a variable names must be there; the one in the directory of settings
may be missing. -/
def file (variables : Variables) (asked : Option (String × String)) (name : String) :
    Flow (Option (String × Bytes)) := do
  match asked with
  | some (who, path) => match ← Flow.put (.text path) with
    | .bytes bytes => return some (path, bytes)
    | .missing => .stop (.usage s!"{who}: {path} is not there")
    | .unreadable why => .stop (.usage s!"{who}: {path}: {why}")
  | none =>
    let some folder := below variables "XDG_CONFIG_HOME" "/.config/fvapi" | return none
    let path := folder ++ "/" ++ name
    match ← Flow.put (.text path) with
    | .bytes bytes => return some (path, bytes)
    | .missing => return none
    | .unreadable why => .stop (.usage s!"{path}: {why}")

/-- A file's text without one line end behind it. -/
def line (bytes : Bytes) : Option String :=
  String.fromUTF8? (if bytes.data.back? == some 10 then bytes.extract 0 (bytes.size - 1) else bytes)

/-- The file `url` says what `FVAPI_URL` would say itself. -/
def address (variables : Variables) : Flow (Option (String × String)) := do
  if let some text := variables.lookup "FVAPI_URL" then return some ("FVAPI_URL", text)
  let some (path, bytes) ← file variables none "url" | return none
  return some (path, (line bytes).getD "")

def builtProfile : String := include_str "../../verify/profile.json"

def readProfile (hash : Bytes → String) (scope : Scope) (bytes : Bytes) : Except String Profile :=
  match Json.decode bytes with
  | .error _ => .error "no JSON"
  | .ok value => match checkProfile hash scope value with
    | .error problem => .error s!"{problem.field}: {problem.detail}"
    | .ok profile => .ok profile

def findOrigin (variables : Variables) : Flow (Except String Origin) := do
  match ← address variables with
  | none => return .error "FVAPI_URL is not set"
  | some (place, text) => match Origin.read text with
    | none => .stop (.usage s!"{place} is no https://HOST[:PORT] (http:// for 127.0.0.1 and [::1])")
    | some origin => return .ok origin

def findKey (variables : Variables) : Flow (Except String String) := do
  match ← file variables (ofVariable variables "FVAPI_KEY_FILE") "key" with
  | none => return .error "FVAPI_KEY_FILE is not set"
  | some (path, bytes) => match (line bytes).filter keyFine with
    | none => .stop (.usage s!"{path} holds no key of the service")
    | some key => return .ok key

def findAuthority (variables : Variables) : Flow (Option Bytes) := do
  match ← file variables (ofVariable variables "FVAPI_CA") "ca.pem" with
  | none => return none
  | some (path, bytes) =>
    if (((String.fromUTF8? bytes).getD "").splitOn "-----BEGIN CERTIFICATE-----").length < 2 then
      .stop (.usage s!"{path} holds no certificate")
    else return some bytes

/-- The file that the option names, else the one of the settings, else this program's own. -/
def findProfile (hash : Bytes → String) (variables : Variables) (option : Option String) :
    Flow Profile := do
  let option := option.map fun path => ("--profile", path)
  match ← file variables (option <|> ofVariable variables "FVAPI_PROFILE") "profile.json" with
  | none => match readProfile hash .service builtProfile.toUTF8 with
    | .error why => .stop (.usage s!"the profile of this program: {why}")
    | .ok profile => return profile
  | some (path, bytes) => match readProfile hash .caller bytes with
    | .error why => .stop (.usage s!"{path}: {why}")
    | .ok profile => return profile

def findJobs (variables : Variables) : Flow (Option Nat) :=
  match variables.lookup "FVAPI_JOBS" with
  | none => return none
  | some text => match Command.number text 16 with
    | none => .stop (.usage "FVAPI_JOBS is no number from 1 to 16")
    | some jobs => return some jobs

/-- The installation that he names has to be one, whatever the command (A2). -/
def findRelease (variables : Variables) : Flow (Option String) :=
  match variables.lookup "FVAPI_LEAN_SYSROOT" with
  | none => return none
  | some path => do
    match ← Flow.put (.release (some path)) with
    | .ok release => return some release
    | .error why => .stop (.usage why)

def read (hash : Bytes → String) (option : Option String) : Flow Settings := do
  let variables ← Flow.put .environment
  let origin ← findOrigin variables
  let key ← findKey variables
  let authority ← findAuthority variables
  let profile ← findProfile hash variables option
  let some cache := variables.lookup "FVAPI_CACHE" <|>
      below variables "XDG_CACHE_HOME" "/.cache/fvapi"
    | .stop (.usage "FVAPI_CACHE is not set, and neither is HOME")
  let jobs ← findJobs variables
  let release ← findRelease variables
  return {
    service := do
      let origin ← origin
      let key ← key
      return { origin, key, authority }
    profile, cache, release, jobs }

end Settings

end Fvapi.Client
