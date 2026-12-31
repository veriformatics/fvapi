import Fvapi.Bundle.Types
import Fvapi.DigestAnswer
import Fvapi.Verify.Recheck
import FvapiKit

/-! The client (contract `docs/contracts/U9-client.md`). One run of a command = a `Flow`: questions
to the world, with every rule that needs no world between them. `Fvapi/Client/Hands.lean` asks them
for real; the claims (`FvapiSelf/Client.lean`) speak of a flow under every answer. -/
namespace Fvapi.Client

open Fvapi.Json (Value)
open Fvapi.Bundle (Bytes Content Listed)
open Fvapi.Verify (Profile Problem)

/-! ### The caller's statement (D2) -/

/-- Why there is none: the causes of `fvapi digest` + two that matter to a re-check alone. -/
inductive Unstated where
  | digest (cause : DigestAnswer.Cause)
  | moduleFile
  | incompleteEnvironment
  deriving DecidableEq, Repr

/-- The statement that the helper read out of the caller's file (E3, first record). -/
structure Stated where
  declaration : String
  digest : String
  /-- The modules that the file's own header names. -/
  imports : List String
  deriving DecidableEq, Repr

/-- What the helper is to make a challenge of (E3, second record): the target's name, X's list of
axioms (none with `--export`), the caller's list, the comparator's fixed targets, the bundle's
paths. -/
structure Wanted where
  name : String
  axioms : Option (List String)
  permitted : List String
  targets : List String
  paths : List String
  deriving DecidableEq, Repr

/-- What the helper is to state of a checker (contract U10 C1): its name, the bytes, what it is said
to answer on them; the axioms that the proof may rest on, the comparator's fixed targets. -/
structure Answering where
  checker : String
  input : Bytes
  verdict : FvapiKit.Verdict
  output : Value
  permitted : List String
  targets : List String

/-- Why no challenge could be made (D3). -/
inductive Unmade where
  | mismatch
  | unprintable
  | taken
  | failed
  deriving DecidableEq, Repr

/-- What the helper made (E3, third record): the axioms that count as permitted, the name of the
false theorem in the canary's export, which of the bundle's modules the caller's file rests on. -/
structure Made where
  name : String
  permitted : List String
  canary : String
  modules : List String
  deriving DecidableEq, Repr

/-! ### Questions + their answers -/

/-- A file that the caller names or that a setting points at. -/
inductive Text where
  | missing
  | unreadable (why : String)
  | bytes (bytes : Bytes)

/-- One run of curl (B1–B4): its standard input, the files `body` + `ca.pem` beside it (with the
second the empty directory `none`), the most bytes that an answer's body may have. -/
structure Sent where
  lines : Bytes
  body : Option Bytes
  authority : Option Bytes
  most : Nat

/-- How it ended: its exit status, its standard output up to `most + 3` bytes, whether more was to
come, its reason (B3). -/
structure Ended where
  exit : Nat
  out : Bytes
  more : Bool
  why : String
  deriving Inhabited

/-- How the comparator ended: no exit status = a signal or no start. -/
structure Ran where
  exit : Option Nat
  late : Bool
  stderr : String

/-- What came of the challenge + of the look at the host, which went side by side (D3, D7, D8):
the problems, + P3's causes for them. -/
structure Ready where
  made : Except (Unmade × String) Made
  problems : List Problem
  causes : List String

/-- A file of the run: its SHA-256 + size, none if it cannot be read. -/
abbrev Sum := Option (String × Nat)

/-- What the checkers read (D6): the three exports by their sums, the comparator's two
configurations as they are, `challenge.json` before `canary.json`. -/
structure Sums where
  whole : Sum
  challenge : Sum
  canary : Sum
  orders : Option Bytes × Option Bytes
  deriving DecidableEq

/-- What the checkers are to do (D6): the axioms by their names, the SHA-256 of the export, how many
of them go at a time. -/
structure Order where
  profile : Profile
  release : String
  axioms : List String
  sha256 : String
  jobs : Option Nat

/-- What came of it: the comparator on export + challenge, on the canary twice, + the kernels, with
the one copy of the export that they all read, as the last of them left it. -/
structure Checks where
  comparator : Ran
  canary : Ran
  kernels : FvaRecheck.Outcome
  copy : Sum

/-- One question to the world. -/
inductive Ask where
  /-- The variables that A1 names, as far as they are set to something. -/
  | environment
  | text (path : String)
  /-- A file whose bytes a checker is to judge, up to the first one too many. -/
  | input (path : String)
  /-- The Lean installation: the one asked for; else the one this program was built with, else
  PATH's. -/
  | release (asked : Option String)
  /-- The cache's directory + a directory of this run in it (C2); or why it can be none. -/
  | start (cache : String)
  | manifest (folder : String)
  | files (folder : String) (listed : List Listed)
  /-- The statement of this file, by this name, as this Lean installation reads it. -/
  | state (file : String) (name : Option String) (release : String)
  /-- An object of the cache, whatever its bytes are. -/
  | kept (sha256 : String)
  | keep (sha256 : String) (object : Bytes)
  | forget (sha256 : String)
  /-- These objects of the cache, one behind the other, are the run's export now: its sum. -/
  | join (pieces : List String)
  /-- These objects are the export of the run's checker now, beside the run's export: its sum. -/
  | source (pieces : List String)
  /-- A copy of the caller's file is the run's export now: its SHA-256 + size. -/
  | borrow (path : String)
  /-- At most four at a time. -/
  | send (runs : List Sent)
  | wait (seconds : Nat)
  | ready (wanted : Wanted) (profile : Profile) (release : String)
  /-- The same for a checker's answer: the checker as `source` defines it, the run's export = the
  certificate (contract U10 C). -/
  | answering (wanted : Answering) (profile : Profile) (release : String)
  /-- What a service asks for its own certificates alone (contract U10 C, D). The maker makes one
  too: the run's export, out of the checker as the file `source` defines it; with its sum. -/
  | certify (wanted : Answering) (source : String) (profile : Profile) (release : String)
  /-- The run's export has its place among the certificates of this state, by this name: the sum of
  what was laid there. -/
  | place (state sha256 : String)
  /-- The machine's own clock, in milliseconds. -/
  | clock
  | sums
  | check (order : Order)
  | unpack (content : Content) (folder : String)
  /-- Unix time in milliseconds. -/
  | now

abbrev Ask.Answer : Ask → Type
  | .environment => List (String × String)
  | .text _ | .input _ | .manifest _ => Text
  | .release _ => Except String String
  | .start _ | .unpack .. => Except String Unit
  | .keep .. | .forget _ | .wait _ => Unit
  | .join _ | .source _ => Sum
  | .borrow _ => Except String (String × Nat)
  | .files .. => Except String Content
  | .state .. => Except (Unstated × String) Stated
  | .kept _ => Option Bytes
  | .send _ => List Ended
  | .ready .. | .answering .. => Ready
  | .certify .. => Ready × Sum
  | .place .. => Except String Sum
  | .sums => Sums
  | .check _ => Checks
  | .clock | .now => Nat

/-! ### What a run tells (F) -/

/-- One kernel's run as the answer names it. -/
abbrev Kernel := Fvapi.Verify.KernelResult

/-- What the bundle says of itself: shown, not vouched for. -/
structure Said where
  bundle : String
  id : Value
  revision : Value
  target : Option Value
  axioms : List String

/-- The record of a re-check (D9, F1), as far as the run got. -/
structure Judged where
  causes : List String
  diagnostics : List String := []
  said : Option Said := none
  statement : Option Stated := none
  modules : List String := []
  name : Option String := none
  permitted : List String := []
  whole : Option (String × Nat) := none
  /-- Is the export the caller's own file? -/
  borrowed : Bool := false
  challenge : Option String := none
  kernels : List Kernel := []
  /-- The profile's id + the comparator's identity in it. -/
  profile : Option (String × String) := none
  atMs : Nat := 0

/-- D9: a pass = no cause was found. -/
def Judged.passed (judged : Judged) : Bool := judged.causes.isEmpty

/-- The re-check of a checker's answer (contract U10 G3): the judgement on its certificate; the
checker's name + the SHA-256 of the export that defines it; the caller's bytes by their SHA-256,
the verdict, the output's canonical text by its SHA-256. -/
structure Rechecked where
  judged : Judged
  checker : Option (String × String) := none
  input : String
  verdict : String
  output : String

/-- What a check tells: the service's answer; why it is none that the caller can go by (`causes`:
another input, no certificate); where the archive lies, if it was taken; the re-check, where he
asked for one. -/
structure Checked where
  answer : Value
  causes : List String := []
  path : Option String := none
  recheck : Option Rechecked := none

inductive Told where
  | usage (why : String)
  | unstated (cause : Unstated) (why : String)
  /-- The target's name is taken in the caller's file (D3). -/
  | taken (why : String)
  /-- An error of the service by its code. -/
  | refused (code why : String)
  | unreachable (why : String)
  | badResponse (why : String)
  | unsupported (why : String)
  | missed (answer : Value)
  | found (answer entry : Value) (path : String) (judged : Option Judged)
  | fetched (entry : Value) (bundle : Value) (path folder : String)
  | verdict (judged : Judged)
  | checked (one : Checked)

/-! ### Flows -/

inductive Flow (α : Type) where
  | done (value : α)
  | stop (told : Told)
  | ask (question : Ask) (next : question.Answer → Flow α)

namespace Flow

def bind {α β : Type} : Flow α → (α → Flow β) → Flow β
  | .done value, next => next value
  | .stop told, _ => .stop told
  | .ask question after, next => .ask question fun answer => (after answer).bind next

instance : Monad Flow where
  pure := .done
  bind := bind

/-- One question, its answer. -/
def put (question : Ask) : Flow question.Answer := .ask question .done

end Flow

end Fvapi.Client
